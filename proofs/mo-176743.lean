import OMAStatements.S_mo_176743

/-
Crux: For every finite-dimensional real normed space E, every smooth vector
field V : E → E, and every K : ℝ≥0 such that V is K-Lipschitz, there exists a
jointly smooth F : ℝ × E → E such that
  (∀ x : E, F (0, x) = x) and
  (∀ (t : ℝ) (x : E), HasDerivAt (fun s : ℝ ↦ F (s, x)) (V (F (t, x))) t) and
  (∀ (s t : ℝ) (x : E), F (s + t, x) = F (s, F (t, x))).
The extension of a local ball isotopy uses this for a Hamiltonian field
with a spatial cutoff, made autonomous by adjoining the time coordinate.
-/

open scoped BigOperators ContDiff Manifold Topology NNReal
open Set Filter Function Metric OMA.S_mo_176743

namespace OMA
section

universe u

variable {K : Type*} {E F : Type u} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def postcompose (f : E → F) (hf : Continuous f) (u : C(K, E)) : C(K, F) :=
  (⟨f, hf⟩ : C(E, F)).comp u

private noncomputable def pointwiseApply :
    C(K, E →L[ℝ] F) →L[ℝ] C(K, E) →L[ℝ] C(K, F) := by
  let L : C(K, E →L[ℝ] F) →ₗ[ℝ] C(K, E) →ₗ[ℝ] C(K, F) :=
    LinearMap.mk₂ ℝ (fun A u ↦ ⟨fun k ↦ A k (u k), A.continuous.clm_apply u.continuous⟩)
      (fun A B u ↦ by ext k; rfl)
      (fun a A u ↦ by ext k; rfl)
      (fun A u v ↦ by ext k; exact (A k).map_add (u k) (v k))
      (fun a A u ↦ by ext k; exact (A k).map_smul a (u k))
  refine LinearMap.mkContinuous₂ (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (E := C(K, E →L[ℝ] F)) (F := C(K, E)) (G := C(K, F)) L 1 ?_
  intro A u
  rw [one_mul]
  refine (ContinuousMap.norm_le (L A u) (mul_nonneg (norm_nonneg A) (norm_nonneg u))).2 fun k ↦ ?_
  change ‖A k (u k)‖ ≤ _
  exact ((A k).le_opNorm (u k)).trans
    (mul_le_mul (A.norm_coe_le_norm k) (u.norm_coe_le_norm k) (norm_nonneg _) (norm_nonneg _))

private lemma pointwiseApply_apply (A : C(K, E →L[ℝ] F)) (u : C(K, E)) (k : K) :
    (pointwiseApply A u) k = A k (u k) := rfl

private lemma postcompose_hasFDerivAt {f : E → F} (hf : ContDiff ℝ 1 f) (u : C(K, E)) :
    HasFDerivAt (postcompose f hf.continuous)
      (pointwiseApply (postcompose (fderiv ℝ f) (hf.continuous_fderiv (by simp)) u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let S := closedBall (0 : E) (‖u‖ + 1)
  have huc := (isCompact_closedBall (0 : E) (‖u‖ + 1)).uniformContinuousOn_of_continuous
    (hf.continuous_fderiv (by simp)).continuousOn
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : C(K, E)) (lt_min hδ zero_lt_one)] with h hh
  have hh' : ‖h‖ < min δ 1 := by simpa [mem_ball, dist_eq_norm] using hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2 fun k ↦ ?_
  let v := u k
  have hv : v ∈ S := by
    rw [mem_closedBall_zero_iff]
    linarith [u.norm_coe_le_norm k]
  have hlocal : ball v (min δ 1) ⊆ S := by
    intro z hz
    rw [mem_ball, dist_eq_norm, lt_min_iff] at hz
    rw [mem_closedBall_zero_iff]
    linarith [norm_le_norm_sub_add z v, u.norm_coe_le_norm k]
  let g : E → F := fun z ↦ f z - fderiv ℝ f v z
  have hg (z : E) : HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f v) z :=
    ((hf.differentiable (by simp) z).hasFDerivAt).sub (ContinuousLinearMap.hasFDerivAt _)
  have hb (z : E) (hz : z ∈ ball v (min δ 1)) :
      ‖fderiv ℝ f z - fderiv ℝ f v‖ ≤ ε := by
    rw [mem_ball, lt_min_iff] at hz
    have hc := hclose z (hlocal (mem_ball.mpr (lt_min hz.1 hz.2))) v hv hz.1
    exact (by simpa only [dist_eq_norm] using hc : ‖fderiv ℝ f z - fderiv ℝ f v‖ < ε).le
  have he : v + h k ∈ ball v (min δ 1) := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left] using
      (h.norm_coe_le_norm k).trans_lt hh'
  have hm := (convex_ball v (min δ 1)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hg z).hasFDerivWithinAt) hb
    (mem_ball_self (lt_min hδ zero_lt_one)) he
  simp only [ContinuousMap.sub_apply, pointwiseApply_apply, postcompose, ContinuousMap.comp_apply,
    ContinuousMap.add_apply, ContinuousMap.coe_mk]
  change ‖f (v + h k) - f v - fderiv ℝ f v (h k)‖ ≤ ε * ‖h‖
  have hrew : g (v + h k) - g v = f (v + h k) - f v - fderiv ℝ f v (h k) := by
    dsimp [g]
    rw [map_add]
    abel
  rw [hrew, add_sub_cancel_left] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm k) hε.le)

private lemma postcompose_contDiff_nat {m : ℕ} {f : E → F} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (postcompose (K := K) f hf.continuous) := by
  induction m generalizing F with
  | zero =>
    apply contDiff_zero.mpr
    exact (⟨f, hf.continuous⟩ : C(E, F)).continuous_postcomp
  | succ m ih =>
    have heq : ((m + 1 : ℕ) : ℕ∞ω) = (m : ℕ∞ω) + 1 := by simp
    simp only [heq, contDiff_succ_iff_fderiv]
    have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
    refine ⟨fun u ↦ (postcompose_hasFDerivAt hf₁ u).differentiableAt, ?_, ?_⟩
    · simp
    · have hfd : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by simpa only [← heq] using (le_rfl : ((m + 1 : ℕ) : ℕ∞ω) ≤ (m + 1 : ℕ)))
      convert pointwiseApply.contDiff.comp (ih hfd) using 1
      funext u
      exact (postcompose_hasFDerivAt hf₁ u).fderiv

private lemma postcompose_contDiff {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (postcompose (K := K) f hf.continuous) := by
  apply contDiff_infty.mpr
  intro m
  exact postcompose_contDiff_nat (contDiff_infty.mp hf m)

end
section

variable {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

private lemma smooth_contractingFixedPoint {U : Set A} (hU : IsOpen U) {P : A × B → B}
    (hP : ContDiff ℝ ∞ P)
    (hC : ∀ a ∈ U, ∃ k : ℝ≥0, ContractingWith k (fun b ↦ P (a, b))) :
    ∃ Y : A → B, ContDiffOn ℝ ∞ Y U ∧ ∀ a ∈ U, IsFixedPt (fun b ↦ P (a, b)) (Y a) := by
  classical
  have hex (a : A) (ha : a ∈ U) : ∃ b, IsFixedPt (fun b ↦ P (a, b)) b := by
    obtain ⟨k, hk⟩ := hC a ha
    exact ⟨hk.fixedPoint _, hk.fixedPoint_isFixedPt⟩
  let Y (a : A) : B := if ha : a ∈ U then (hex a ha).choose else 0
  have hy (a : A) (ha : a ∈ U) : IsFixedPt (fun b ↦ P (a, b)) (Y a) := by
    simpa only [Y, dif_pos ha] using (hex a ha).choose_spec
  refine ⟨Y, hU.contDiffOn_iff.mpr ?_, hy⟩
  intro a ha
  let b := Y a
  let S : A × B → B := fun ab ↦ ab.2 - P ab
  have hS : ContDiffAt ℝ ∞ S (a, b) := (contDiff_snd.sub hP).contDiffAt
  have hD : (fderiv ℝ S (a, b) ∘L ContinuousLinearMap.inr ℝ A B).IsInvertible := by
    have he : fderiv ℝ S (a, b) ∘L ContinuousLinearMap.inr ℝ A B =
        1 - fderiv ℝ (fun y ↦ P (a, y)) b := by
      have hslice := (hS.differentiableAt (by simp)).hasFDerivAt.comp b (hasFDerivAt_prodMk_right a b)
      have hd := ((hP.differentiable (by simp) (a, b)).hasFDerivAt.comp b
        (hasFDerivAt_prodMk_right a b))
      have hid : HasFDerivAt (fun y : B ↦ y) (1 : B →L[ℝ] B) b := hasFDerivAt_id b
      change HasFDerivAt (fun y : B ↦ y - P (a, y)) _ b at hslice
      rw [← hslice.fderiv]
      exact (hid.sub hd.differentiableAt.hasFDerivAt).fderiv
    rw [he]
    obtain ⟨k, hk⟩ := hC a ha
    have hnorm := norm_fderiv_le_of_lipschitz ℝ (x₀ := b) hk.2
    have hlt : (k : ℝ) < 1 := by exact_mod_cast hk.1
    obtain ⟨u, hu⟩ := isUnit_one_sub_of_norm_lt_one (hnorm.trans_lt hlt)
    exact ⟨ContinuousLinearEquiv.ofUnit u, hu⟩
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hS.contDiffAt_implicitFunction hn hD).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds ha, hS.eventually_apply_implicitFunction hn hD] with a' ha' h'
  obtain ⟨k, hk⟩ := hC a' ha'
  apply hk.fixedPoint_unique' (hy a' ha')
  change P (a', hS.implicitFunction hn hD a') = hS.implicitFunction hn hD a'
  have hz : S (a, b) = 0 := sub_eq_zero.mpr (hy a ha).symm
  exact (sub_eq_zero.mp (h'.trans hz)).symm

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private noncomputable def extendCurve (u : C(unitInterval, E)) : ℝ → E :=
  u ∘ projIcc 0 1 zero_le_one

private lemma extendCurve_continuous (u : C(unitInterval, E)) :
    Continuous (extendCurve u) :=
  u.continuous.comp continuous_projIcc

private noncomputable def curvePrimitive : C(unitInterval, E) →L[ℝ] C(unitInterval, E) := by
  let L : C(unitInterval, E) →ₗ[ℝ] C(unitInterval, E) :=
    { toFun := fun u ↦
        ⟨fun s ↦ ∫ r in 0..(s : ℝ), extendCurve u r,
          (intervalIntegral.continuous_primitive
            (fun a b ↦ (extendCurve_continuous u).intervalIntegrable a b) 0).comp
              continuous_subtype_val⟩
      map_add' := fun u v ↦ by
        ext s
        exact intervalIntegral.integral_add
          ((extendCurve_continuous u).intervalIntegrable _ _)
          ((extendCurve_continuous v).intervalIntegrable _ _)
      map_smul' := fun c u ↦ by
        ext s
        exact intervalIntegral.integral_smul c (extendCurve u) }
  exact L.mkContinuous 1 fun u ↦ by
    rw [one_mul]
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s ↦ ?_
    change ‖∫ r in 0..(s : ℝ), extendCurve u r‖ ≤ ‖u‖
    have hb (r : ℝ) (_ : r ∈ uIoc 0 (s : ℝ)) : ‖extendCurve u r‖ ≤ ‖u‖ :=
      u.norm_coe_le_norm _
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (by
      rw [sub_zero, abs_of_nonneg s.2.1]
      exact mul_le_of_le_one_right (norm_nonneg _) s.2.2)


end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def normalizedPicard {V : E → E} (hV : Continuous V)
    (p : ℝ × E) (u : C(unitInterval, E)) : C(unitInterval, E) :=
  ContinuousLinearMap.const ℝ unitInterval p.2 +
    p.1 • curvePrimitive (postcompose V hV u)

private lemma normalizedPicard_apply {V : E → E} (hV : Continuous V)
    (p : ℝ × E) (u : C(unitInterval, E)) (s : unitInterval) :
    normalizedPicard hV p u s = p.2 + p.1 • ∫ r in 0..(s : ℝ), V (extendCurve u r) := rfl

private lemma normalizedPicard_contDiff {V : E → E} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (fun z : (ℝ × E) × C(unitInterval, E) ↦ normalizedPicard hV.continuous z.1 z.2) :=
  by
    unfold normalizedPicard
    refine ContDiff.add ?_ ?_
    · let L : E →L[ℝ] C(unitInterval, E) := ContinuousLinearMap.const ℝ unitInterval
      exact L.contDiff.comp contDiff_fst.snd
    · exact contDiff_fst.fst.smul (curvePrimitive.contDiff.comp
        ((postcompose_contDiff hV).comp contDiff_snd))

private lemma normalizedPicard_iterate_bound {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V)
    (p : ℝ × E) (u v : C(unitInterval, E)) (m : ℕ) (s : unitInterval) :
    dist (((normalizedPicard hV.continuous p)^[m] u) s)
        (((normalizedPicard hV.continuous p)^[m] v) s) ≤
      (‖p.1‖ * (K : ℝ)) ^ m * (s : ℝ) ^ m / m.factorial * dist u v := by
  induction m generalizing s with
  | zero =>
    simpa using ContinuousMap.dist_apply_le_dist (f := u) (g := v) s
  | succ m ih =>
    let f := V ∘ extendCurve ((normalizedPicard hV.continuous p)^[m] u)
    let g := V ∘ extendCurve ((normalizedPicard hV.continuous p)^[m] v)
    have hf : Continuous f := hV.continuous.comp (extendCurve_continuous _)
    have hg : Continuous g := hV.continuous.comp (extendCurve_continuous _)
    let A : ℝ := (K : ℝ) * ((‖p.1‖ * (K : ℝ)) ^ m / m.factorial) * dist u v
    rw [iterate_succ_apply', iterate_succ_apply', normalizedPicard_apply, normalizedPicard_apply,
      dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    change ‖p.1‖ * ‖(∫ r in 0..(s : ℝ), f r) - ∫ r in 0..(s : ℝ), g r‖ ≤ _
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have hb : ‖∫ r in 0..(s : ℝ), f r - g r‖ ≤ ∫ r in 0..(s : ℝ), A * r ^ m := by
      apply intervalIntegral.norm_integral_le_of_norm_le s.2.1 _ (Continuous.intervalIntegrable (by fun_prop) _ _)
      exact Filter.Eventually.of_forall fun r hr ↦ by
        have hs : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.trans s.2.2⟩
        rw [← dist_eq_norm]
        refine (hV.dist_le_mul _ _).trans ?_
        simp only [extendCurve, Function.comp_apply, projIcc_of_mem _ hs]
        dsimp [A]
        have B := mul_le_mul_of_nonneg_left (ih ⟨r, hs⟩) K.coe_nonneg
        change _ ≤ (K : ℝ) * ((‖p.1‖ * (K : ℝ)) ^ m * r ^ m / m.factorial * dist u v) at B
        exact B.trans_eq (by simp only [Real.norm_eq_abs]; ring)
    refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero m),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ (‖p.1‖ * (K : ℝ))]
    dsimp [A]
    field_simp

private lemma normalizedPicard_iterate_contracts {V : E → E} {K : ℝ≥0}
    (hV : LipschitzWith K V) {T : ℝ} (hT : 0 ≤ T) :
    ∃ m : ℕ, ∃ k : ℝ≥0, ∀ p : ℝ × E, ‖p.1‖ ≤ T →
      ContractingWith k (normalizedPicard hV.continuous p)^[m] := by
  obtain ⟨m, hm⟩ := (FloorSemiring.tendsto_pow_div_factorial_atTop (T * (K : ℝ))).eventually
    (gt_mem_nhds zero_lt_one) |>.exists
  let k : ℝ≥0 := ⟨(T * (K : ℝ)) ^ m / m.factorial, by positivity⟩
  refine ⟨m, k, fun p hp ↦ ⟨hm, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩⟩
  rw [ContinuousMap.dist_le]
  · intro s
    refine (normalizedPicard_iterate_bound hV p u v m s).trans ?_
    change _ ≤ (T * (K : ℝ)) ^ m / m.factorial * dist u v
    have hs : (s : ℝ) ^ m ≤ 1 := by
      simpa using (pow_le_pow_left₀ s.2.1 s.2.2 m)
    calc
      _ ≤ (T * (K : ℝ)) ^ m * 1 / m.factorial * dist u v := by gcongr; exact pow_nonneg s.2.1 _
      _ = _ := by rw [mul_one]
  · positivity

private lemma normalizedPicard_iterate_contDiff {V : E → E} (hV : ContDiff ℝ ∞ V) (m : ℕ) :
    ContDiff ℝ ∞ (fun z : (ℝ × E) × C(unitInterval, E) ↦
      ((normalizedPicard hV.continuous z.1)^[m]) z.2) := by
  induction m with
  | zero => exact contDiff_snd
  | succ m ih =>
    simpa only [iterate_succ_apply', Function.comp_def] using
      (normalizedPicard_contDiff hV).comp (contDiff_fst.prodMk ih)

private lemma smooth_normalized_solution {V : E → E} (hV : ContDiff ℝ ∞ V)
    {K : ℝ≥0} (hK : LipschitzWith K V) :
    ∃ Y : ℝ × E → C(unitInterval, E), ContDiff ℝ ∞ Y ∧
      ∀ p, IsFixedPt (normalizedPicard hV.continuous p) (Y p) := by
  classical
  have hex (p : ℝ × E) : ∃! u, IsFixedPt (normalizedPicard hV.continuous p) u := by
    obtain ⟨m, k, hc⟩ := normalizedPicard_iterate_contracts hK (norm_nonneg p.1)
    have h := hc p le_rfl
    refine ⟨h.fixedPoint _, h.isFixedPt_fixedPoint_iterate, fun v hv ↦ ?_⟩
    exact h.fixedPoint_unique (hv.iterate m)
  choose Y hY huniq using hex
  refine ⟨Y, contDiff_iff_contDiffAt.mpr fun p ↦ ?_, hY⟩
  let T := ‖p.1‖ + 1
  let U : Set (ℝ × E) := {q | ‖q.1‖ < T}
  have hU : IsOpen U := isOpen_lt continuous_fst.norm continuous_const
  have hpU : p ∈ U := by exact lt_add_one ‖p.1‖
  obtain ⟨m, k, hc⟩ := normalizedPicard_iterate_contracts hK (show 0 ≤ T from add_nonneg (norm_nonneg _) zero_le_one)
  obtain ⟨Z, hZ, hfix⟩ := smooth_contractingFixedPoint hU (normalizedPicard_iterate_contDiff hV m)
    (fun q hq ↦ ⟨k, hc q (le_of_lt hq)⟩)
  apply ((hU.contDiffOn_iff.mp hZ) hpU).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hpU] with q hq
  exact (hc q (le_of_lt hq)).fixedPoint_unique' ((hY q).iterate m) (hfix q hq)

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma smooth_euclidean_flow {V : E → E} (hV : ContDiff ℝ ∞ V)
    {K : ℝ≥0} (hK : LipschitzWith K V) :
    ∃ F : ℝ × E → E, ContDiff ℝ ∞ F ∧ (∀ x, F (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s ↦ F (s, x)) (V (F (t, x))) t) ∧
      ∀ s t x, F (s + t, x) = F (s, F (t, x)) := by
  obtain ⟨Y, hY, hfix⟩ := smooth_normalized_solution hV hK
  let F (tx : ℝ × E) := Y tx 1
  have hF : ContDiff ℝ ∞ F := by
    let L : C(unitInterval, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ (1 : unitInterval)
    exact L.contDiff.comp hY
  have heq (a : ℝ) (x : E) (s : unitInterval) :
      Y (a, x) s = x + a • ∫ r in 0..(s : ℝ), V (extendCurve (Y (a, x)) r) :=
    congrArg (fun u : C(unitInterval, E) ↦ u s) (hfix (a, x)).eq.symm
  have hzero (x : E) : F (0, x) = x := by
    simpa [F] using heq 0 x 1
  have hscale (a : ℝ) (x : E) (s : unitInterval) : F (a * s, x) = Y (a, x) s := by
    let g (t : unitInterval) : unitInterval :=
      ⟨(s : ℝ) * t, mul_nonneg s.2.1 t.2.1,
        (mul_le_mul_of_nonneg_left t.2.2 s.2.1).trans (by simpa using s.2.2)⟩
    have hg : Continuous g := (continuous_const.mul continuous_subtype_val).subtype_mk _
    let w : C(unitInterval, E) := (Y (a, x)).comp ⟨g, hg⟩
    have hw : IsFixedPt (normalizedPicard hV.continuous (a * (s : ℝ), x)) w := by
      ext t
      rw [normalizedPicard_apply]
      change x + (a * (s : ℝ)) • (∫ r in 0..(t : ℝ), V (extendCurve w r)) =
        Y (a, x) (g t)
      rw [heq a x (g t), mul_smul]
      congr 2
      change (s : ℝ) • (∫ r in 0..(t : ℝ), V (extendCurve w r)) =
        ∫ r in 0..(s : ℝ) * t, V (extendCurve (Y (a, x)) r)
      have hi := intervalIntegral.smul_integral_comp_mul_left
        (f := fun r ↦ V (extendCurve (Y (a, x)) r)) (a := 0) (b := (t : ℝ)) (s : ℝ)
      rw [mul_zero] at hi
      rw [← hi]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le t.2.1] at hr
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1, hr.2.trans t.2.2⟩
      have hsr : (s : ℝ) * r ∈ Icc (0 : ℝ) 1 := (g ⟨r, hr'⟩).2
      simp only [Function.comp_apply, extendCurve, projIcc_of_mem _ hr', projIcc_of_mem _ hsr,
        w, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      rfl
    obtain ⟨m, k, hc⟩ := normalizedPicard_iterate_contracts hK (norm_nonneg (a * (s : ℝ)))
    have h := (hc (a * (s : ℝ), x) le_rfl).fixedPoint_unique'
      ((hfix (a * (s : ℝ), x)).iterate m) (hw.iterate m)
    change Y (a * (s : ℝ), x) 1 = _
    rw [h]
    have hg1 : g 1 = s := Subtype.ext (mul_one _)
    exact congrArg (Y (a, x)) hg1
  have hscaled (a : ℝ) (x : E) (s : unitInterval) :
      HasDerivWithinAt (fun r : ℝ ↦ F (a * r, x)) (a • V (F (a * s, x))) (Icc 0 1) s := by
    let v := V ∘ extendCurve (Y (a, x))
    have hv : Continuous v := hV.continuous.comp (extendCurve_continuous _)
    have hd := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 s)
      (hv.stronglyMeasurableAtFilter _ _) hv.continuousAt
    have hh := (hd.const_smul a).const_add x
    have hs : v s = V (F (a * s, x)) := by
      rw [hscale]
      simp only [v, extendCurve, Function.comp_apply, projIcc_val]
    rw [hs] at hh
    apply hh.hasDerivWithinAt.congr
    · intro r hr
      exact (hscale a x ⟨r, hr⟩).trans (heq a x ⟨r, hr⟩)
    · exact (hscale a x s).trans (heq a x s)
  have hder (t : ℝ) (x : E) : HasDerivAt (fun s ↦ F (s, x)) (V (F (t, x))) t := by
    by_cases ht : t = 0
    · subst t
      have h := hscaled 1 x (0 : unitInterval)
      change HasDerivWithinAt (fun r : ℝ ↦ F (1 * r, x)) (1 • V (F (1 * 0, x)))
        (Icc 0 1) 0 at h
      simp only [one_smul, one_mul] at h
      have hslice : ContDiff ℝ ∞ (fun r : ℝ ↦ F (r, x)) :=
        hF.comp (contDiff_id.prodMk (contDiff_const (c := x)))
      have hd : DifferentiableAt ℝ (fun s ↦ F (s, x)) 0 :=
        hslice.differentiable (by simp) 0
      have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) 0 :=
        (uniqueDiffOn_Icc zero_lt_one) _ ⟨le_rfl, zero_le_one⟩
      rw [← h.derivWithin hu, hd.derivWithin hu]
      exact hd.hasDerivAt
    · let a := 2 * t
      let s : unitInterval := ⟨1 / 2, by norm_num⟩
      have ha : a ≠ 0 := mul_ne_zero (by norm_num) ht
      have hs : t / a = (s : ℝ) := by dsimp [a, s]; field_simp
      have ht' : a * (s : ℝ) = t := by rw [← hs]; field_simp
      have hd := (hscaled a x s).hasDerivAt
        (Icc_mem_nhds (show 0 < (s : ℝ) by norm_num [s]) (show (s : ℝ) < 1 by norm_num [s]))
      rw [ht'] at hd
      have hh := (hs.symm ▸ hd).scomp t ((hasDerivAt_id t).div_const a)
      have he : (1 / a : ℝ) • a • V (F (t, x)) = V (F (t, x)) := by
        rw [smul_smul, one_div, inv_mul_cancel₀ ha, one_smul]
      rw [he] at hh
      convert hh using 1
      funext r
      change F (r, x) = F (a * (r / a), x)
      congr 1
      field_simp
  refine ⟨F, hF, hzero, hder, fun s t x ↦ ?_⟩
  have he : (fun r : ℝ ↦ F (r + t, x)) = fun r ↦ F (r, F (t, x)) := by
    apply ODE_solution_unique_univ (v := fun _ z ↦ V z) (s := fun _ ↦ univ)
      (t₀ := 0) (fun _ ↦ hK.lipschitzOnWith)
    · intro r
      refine ⟨?_, mem_univ _⟩
      simpa only [one_smul, Function.comp_def, id_eq] using (hder (r + t) x).scomp r ((hasDerivAt_id r).add_const t)
    · exact fun r ↦ ⟨hder r _, mem_univ _⟩
    · simp [hzero]
  exact congrFun he s

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma compact_time_flow {V : ℝ × E → E} (hV : ContDiff ℝ ∞ V)
    (hc : HasCompactSupport V) {U : Set E} (hs : tsupport V ⊆ Prod.snd ⁻¹' U) :
    ∃ F J : ℝ × E → E, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ J ∧
      (∀ x, F (0, x) = x) ∧
      (∀ t x, HasDerivAt (fun s ↦ F (s, x)) (V (t, F (t, x))) t) ∧
      (∀ t, LeftInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x))) ∧
      (∀ t, RightInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x))) ∧
      (∀ t x, x ∉ U → F (t, x) = x) ∧
      (∀ t, MapsTo (fun x ↦ F (t, x)) U U) ∧
      ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ γ : ℝ → E,
        ContinuousOn γ (Icc 0 t₁) →
        (∀ t ∈ Ico 0 t₁, HasDerivWithinAt γ (V (t, γ t)) (Ici t) t) →
        γ t₁ = F (t₁, γ 0) := by
  let W : ℝ × E → ℝ × E := fun p ↦ (1, V p)
  have hW : ContDiff ℝ ∞ W := contDiff_const.prodMk hV
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hV (by simp)
  have hL : LipschitzWith K W := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist ((1 : ℝ), V p) (1, V q) ≤ _
    simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist (V p) (V q))]
      using hK.dist_le_mul p q
  obtain ⟨G, hG, h0, hd, hadd⟩ := smooth_euclidean_flow hW hL
  have hfst (t : ℝ) (p : ℝ × E) : (G (t, p)).1 = t + p.1 := by
    let L : (ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
    have h (s : ℝ) : HasDerivAt (fun r ↦ (G (r, p)).1 - (r + p.1)) 0 s := by
      have hh := L.hasFDerivAt.comp_hasDerivAt s (hd s p)
      have hi : HasDerivAt (fun r : ℝ ↦ r + p.1) 1 s := (hasDerivAt_id s).add_const _
      change HasDerivAt (fun r ↦ (G (r, p)).1) 1 s at hh
      change HasDerivAt ((fun r ↦ (G (r, p)).1) - fun r ↦ r + p.1) 0 s
      simpa only [sub_self] using hh.sub hi
    have he := is_const_of_deriv_eq_zero (fun s ↦ (h s).differentiableAt)
      (fun s ↦ (h s).deriv) t 0
    exact sub_eq_zero.mp (by simpa only [h0 p, zero_add, sub_self] using he)
  let F : ℝ × E → E := fun tx ↦ (G (tx.1, (0, tx.2))).2
  have hF : ContDiff ℝ ∞ F :=
    (hG.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))).snd
  have hf0 (x : E) : F (0, x) = x := congrArg Prod.snd (h0 (0, x))
  have hfder (t : ℝ) (x : E) : HasDerivAt (fun s ↦ F (s, x)) (V (t, F (t, x))) t := by
    have h := (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hd t (0, x))
    have he : G (t, ((0 : ℝ), x)) = (t, F (t, x)) :=
      Prod.ext (by simpa using hfst t (0, x)) rfl
    rw [he] at h
    exact h
  let J : ℝ × E → E := fun ty ↦ (G (-ty.1, ty)).2
  have hJ : ContDiff ℝ ∞ J := (hG.comp (contDiff_fst.neg.prodMk contDiff_id)).snd
  have hinv (t : ℝ) : LeftInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x)) ∧
      RightInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x)) := by
    let g : E → E := fun y ↦ J (t, y)
    have hgF (x : E) : g (F (t, x)) = x := by
      have he : G (t, ((0 : ℝ), x)) = (t, F (t, x)) :=
        Prod.ext (by simpa using hfst t (0, x)) rfl
      change (G (-t, (t, F (t, x)))).2 = x
      rw [← he, ← hadd, neg_add_cancel, h0]
    have hFg (y : E) : F (t, g y) = y := by
      have he : G (-t, (t, y)) = (0, g y) :=
        Prod.ext (by simpa using hfst (-t) (t, y)) rfl
      change (G (t, (0, g y))).2 = y
      rw [← he, ← hadd, add_neg_cancel, h0]
    exact ⟨hgF, hFg⟩
  have hslice (t : ℝ) : LipschitzWith K (fun x ↦ V (t, x)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg : 0 ≤ dist x y)]
        using hK.dist_le_mul (t, x) (t, y)
  have hout (t : ℝ) (x : E) (hx : x ∉ U) : F (t, x) = x := by
    have hconst (t : ℝ) : V (t, x) = 0 :=
      notMem_support.mp fun h ↦ hx (hs (subset_tsupport _ h))
    have he : (fun r ↦ F (r, x)) = fun _ ↦ x :=
      ODE_solution_unique_univ (s := fun _ ↦ univ) (t₀ := 0)
        (fun t ↦ (hslice t).lipschitzOnWith) (fun r ↦ ⟨hfder r x, mem_univ _⟩)
        (fun r ↦ ⟨by simpa only [hconst r] using hasDerivAt_const r x, mem_univ _⟩) (hf0 x)
    exact congrFun he t
  refine ⟨F, J, hF, hJ, hf0, hfder, fun t ↦ (hinv t).1, fun t ↦ (hinv t).2, hout, ?_, ?_⟩
  · intro t x hx
    by_contra h
    have he := hout t (F (t, x)) h
    have hfx : F (t, x) = x := (hinv t).1.injective he
    apply h
    change F (t, x) ∈ U
    rw [hfx]
    exact hx
  · intro t₁ hle γ hγ hγ'
    exact ODE_solution_unique hslice hγ hγ'
      (HasDerivAt.continuousOn fun t _ ↦ hfder t (γ 0))
      (fun t _ ↦ (hfder t (γ 0)).hasDerivWithinAt) (hf0 (γ 0)).symm ⟨hle, le_rfl⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def formFlat :
    (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  let L : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
  ((ContinuousLinearMap.compL ℝ E (E [⋀^Fin 1]→L[ℝ] ℝ) (E →L[ℝ] ℝ)) L).comp
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap

private lemma formFlat_apply (A : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    formFlat A u v = A ![u, v] := by
  let L := ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
  change L.symm (A.curryLeft u) v = _
  have h := congrArg (fun B : E [⋀^Fin 1]→L[ℝ] ℝ ↦ B ![v]) (L.apply_symm_apply (A.curryLeft u))
  change L.symm (A.curryLeft u) v = A (Matrix.vecCons u ![v]) at h
  exact h

private lemma formFlat_invertible (A : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ u, (∀ v, A ![u, v] = 0) → u = 0) :
    (formFlat A).IsInvertible := by
  let L := (formFlat A).toLinearMap
  have hinj : Injective L := by
    apply (LinearMap.ker_eq_bot (f := L)).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    apply hA u
    intro v
    rw [← formFlat_apply]
    change formFlat A u = 0 at hu
    simp [hu]
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq]
    exact Subspace.dual_finrank_eq.symm
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
  exact ⟨(LinearEquiv.ofBijective L ⟨hinj, hsurj⟩).toContinuousLinearEquiv, rfl⟩

private lemma cutoff_hamiltonianField {U : Set E} (hU : IsOpen U)
    {form : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hform : ContDiffOn ℝ ∞ form U)
    (hnd : ∀ x ∈ U, ∀ u, (∀ v, form x ![u, v] = 0) → u = 0)
    {H : ℝ × E → ℝ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hs : tsupport H ⊆ Prod.snd ⁻¹' U) :
    ∃ V : ℝ × E → E, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧
      tsupport V ⊆ tsupport H ∧
      ∀ t x, x ∈ U → ∀ u, form x ![V (t, x), u] = fderiv ℝ H (t, x) (0, u) := by
  classical
  let D (tx : ℝ × E) : E →L[ℝ] ℝ := fderiv ℝ H tx ∘L ContinuousLinearMap.inr ℝ ℝ E
  let B (tx : ℝ × E) := formFlat (form tx.2)
  let f (tx : ℝ × E) : E := (ContinuousLinearMap.inverse (B tx)) (D tx)
  let V (tx : ℝ × E) : E := if tx.2 ∈ U then f tx else 0
  have hD : ContDiff ℝ ∞ D := (hH.fderiv_right (by simp)).clm_comp contDiff_const
  have hB : ∀ p : ℝ × E, p.2 ∈ U → ContDiffAt ℝ ∞ B p := by
    intro p hp
    let L : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ := formFlat
    have hL : ContDiff ℝ ∞ (fun a : E [⋀^Fin 2]→L[ℝ] ℝ ↦ L a) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
        (E := E [⋀^Fin 2]→L[ℝ] ℝ) (F := E →L[ℝ] E →L[ℝ] ℝ) L
    exact hL.contDiffAt.comp p
      (((hU.contDiffOn_iff.mp hform) hp).comp p contDiff_snd.contDiffAt)
  have hi : ∀ p : ℝ × E, p.2 ∈ U → (B p).IsInvertible :=
    fun p hp ↦ formFlat_invertible _ (hnd _ hp)
  have hs' : support V ⊆ tsupport H := by
    intro p hp
    by_contra he
    have h0 : fderiv ℝ H p = 0 := by
      have hf : H =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp he
      rw [hf.fderiv_eq]
      exact fderiv_const_apply 0
    apply hp
    simp [V, f, D, h0]
  have hsup : tsupport V ⊆ tsupport H := closure_minimal hs' (isClosed_tsupport _)
  refine ⟨V, contDiff_iff_contDiffAt.mpr ?_, hc.of_isClosed_subset (isClosed_tsupport _) hsup, hsup, ?_⟩
  · intro p
    by_cases hp : p.2 ∈ U
    · have hf : ContDiffAt ℝ ∞ f p :=
        ((hi p hp).contDiffAt_map_inverse.comp p (hB p hp)).clm_apply hD.contDiffAt
      apply hf.congr_of_eventuallyEq
      filter_upwards [(hU.preimage continuous_snd).mem_nhds hp] with q hq
      exact if_pos hq
    · have hnp : p ∉ tsupport V := fun hn ↦ hp (hs (hsup hn))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hnp)
  · intro t x hx u
    rcases hi (t, x) hx with ⟨e, he⟩
    have hfix : B (t, x) (f (t, x)) = D (t, x) := by
      dsimp only [f]
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply _
    rw [← formFlat_apply]
    change formFlat (form x) (if x ∈ U then f (t, x) else 0) u = _
    rw [if_pos hx]
    exact congrArg (fun l : E →L[ℝ] ℝ ↦ l u) hfix

end
section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma closed_horizontal_constant {U : Set E} (hU : IsOpen U)
    {A : ℝ × E → (ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ}
    (hA : ∀ z : ℝ × E, z.2 ∈ U → DifferentiableAt ℝ A z)
    (hclosed : ∀ z : ℝ × E, z.2 ∈ U → extDeriv A z = 0)
    (hhor : ∀ z : ℝ × E, z.2 ∈ U → ∀ w : ℝ × E, A z ![(1, 0), w] = 0)
    {x : E} (hx : x ∈ U) (u v : E) (t s : ℝ) :
    A (t, x) ![(0, u), (0, v)] = A (s, x) ![(0, u), (0, v)] := by
  let k : ℝ × E := (1, 0)
  let U' : Set (ℝ × E) := Prod.snd ⁻¹' U
  let w : Fin 3 → ℝ × E := ![k, (0, u), (0, v)]
  let C (t : ℝ) := A (t, x) ![(0, u), (0, v)]
  have hd (t : ℝ) : HasDerivAt C 0 t := by
    have hAu := hA (t, x) hx
    have hz (b : ℝ × E) :
        fderiv ℝ (fun z : ℝ × E ↦ A z ![k, b]) (t, x) = 0 := by
      have he : (fun z : ℝ × E ↦ A z ![k, b]) =ᶠ[𝓝 (t, x)] 0 := by
        filter_upwards [(hU.preimage continuous_snd).mem_nhds (show (t, x) ∈ U' from hx)] with q hq
        exact hhor q hq b
      rw [he.fderiv_eq]
      exact fderiv_const_apply 0
    have hw0 : (0 : Fin 3).removeNth w = ![(0, u), (0, v)] := by
      funext i; fin_cases i <;> rfl
    have hw1 : (1 : Fin 3).removeNth w = ![k, (0, v)] := by
      funext i; fin_cases i <;> rfl
    have hw2 : (2 : Fin 3).removeNth w = ![k, (0, u)] := by
      funext i; fin_cases i <;> rfl
    have he := extDeriv_apply hAu w
    rw [hclosed (t, x) hx, Fin.sum_univ_three, hw0, hw1, hw2, hz (0, v), hz (0, u)] at he
    have hd0 : fderiv ℝ (fun z : ℝ × E ↦ A z ![(0, u), (0, v)]) (t, x) k = 0 := by
      simpa [w] using he.symm
    let L := ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ (![(0, u), (0, v)] : Fin 2 → ℝ × E)
    have hA' : DifferentiableAt ℝ (fun z : ℝ × E ↦ A z ![(0, u), (0, v)]) (t, x) :=
      L.differentiableAt.comp _ hAu
    have hpair : HasDerivAt (fun r : ℝ ↦ (r, x)) k t := by
      exact (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hC := hA'.hasFDerivAt.comp_hasDerivAt t hpair
    rw [hd0] at hC
    exact hC
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t s

end
private lemma form_comp_pair {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace F] [AddCommGroup F] [Module ℝ F]
    (A : F [⋀^Fin 2]→L[ℝ] ℝ) (D : E →L[ℝ] F) (u v : E) :
    (A.compContinuousLinearMap D) ![u, v] = A ![D u, D v] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl


section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hamiltonian_flow_preserves {U : Set E} (hU : IsOpen U)
    {σ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ U)
    (hclosed : ∀ x ∈ U, extDeriv σ x = 0)
    {H : ℝ × E → ℝ} (hH : ContDiff ℝ ∞ H) {V : ℝ × E → E}
    (hV : ∀ t x, x ∈ U → ∀ u, σ x ![V (t, x), u] = fderiv ℝ H (t, x) (0, u))
    {F : ℝ × E → E} (hF : ContDiff ℝ ∞ F)
    (h0 : ∀ x, F (0, x) = x)
    (hd : ∀ t x, HasDerivAt (fun s ↦ F (s, x)) (V (t, F (t, x))) t)
    (hmap : ∀ t, MapsTo (fun x ↦ F (t, x)) U U) :
    ∀ t x, x ∈ U → ∀ u v,
      let D := fderiv ℝ (fun y ↦ F (t, y)) x
      σ (F (t, x)) ![D u, D v] = σ x ![u, v] := by
  have htwo : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  let P : (ℝ × E) →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E
  let C : (ℝ × E) [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × E) ℝ (0 : Fin 1)
      (ContinuousLinearMap.fst ℝ ℝ E)
  let α (p : ℝ × E) := H p • C
  let B (p : ℝ × E) := (σ p.2).compContinuousLinearMap P
  let Ω (p : ℝ × E) := B p + extDeriv α p
  let G (p : ℝ × E) := (p.1, F p)
  let A (p : ℝ × E) := (Ω (G p)).compContinuousLinearMap (fderiv ℝ G p)
  have hα : ContDiff ℝ ∞ α := hH.smul contDiff_const
  have hdα (p a b : ℝ × E) :
      extDeriv α p ![a, b] = fderiv ℝ H p a * b.1 - fderiv ℝ H p b * a.1 := by
    let w : Fin 2 → ℝ × E := ![a, b]
    have h0w : (0 : Fin 2).removeNth w = ![b] := by
      funext i
      fin_cases i
      rfl
    have h1w : (1 : Fin 2).removeNth w = ![a] := by
      funext i
      fin_cases i
      rfl
    have he (c : ℝ × E) :
        fderiv ℝ (fun p ↦ α p ![c]) p = c.1 • fderiv ℝ H p := by
      have hg : (fun p ↦ α p ![c]) = fun p ↦ H p * c.1 := by
        funext q
        rfl
      rw [hg]
      simpa [mul_comm] using ((hH.differentiable (by simp) p).hasFDerivAt.mul_const c.1).fderiv
    rw [extDeriv_apply (hα.differentiable (by simp) p) w, Fin.sum_univ_two, h0w, h1w, he, he]
    simp [w, sub_eq_add_neg, mul_comm]
  have hσd (p : ℝ × E) (hp : p.2 ∈ U) : DifferentiableAt ℝ σ p.2 :=
    ((hU.contDiffOn_iff.mp hσ hp) : ContDiffAt ℝ ∞ σ p.2).differentiableAt (by simp)
  have hBd (p : ℝ × E) (hp : p.2 ∈ U) : DifferentiableAt ℝ B p :=
    ((hσd p hp).comp p P.differentiableAt).continuousAlternatingMapCompContinuousLinearMap
      (differentiableAt_const P)
  have hαd : Differentiable ℝ (extDeriv α) := by
    let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ (ℝ × E) ℝ
    have h : ContDiff ℝ ∞ (extDeriv α) := L.contDiff.comp (hα.fderiv_right (by simp))
    exact h.differentiable (by simp)
  have hΩd (p : ℝ × E) (hp : p.2 ∈ U) : DifferentiableAt ℝ Ω p :=
    (hBd p hp).add (hαd p)
  have hΩclosed (p : ℝ × E) (hp : p.2 ∈ U) : extDeriv Ω p = 0 := by
    have he : fderiv ℝ Prod.snd p = P := P.hasFDerivAt.fderiv
    have hc := extDeriv_pullback (f := Prod.snd) (x := p) (hσd p hp)
      (contDiff_snd.contDiffAt : ContDiffAt ℝ ∞ Prod.snd p) htwo
    rw [he, hclosed p.2 hp] at hc
    have hc' : extDeriv B p = 0 := by
      have hbe : B = fun q ↦ (σ q.2).compContinuousLinearMap (fderiv ℝ Prod.snd q) := by
        funext q
        rw [show fderiv ℝ Prod.snd q = P from P.hasFDerivAt.fderiv]
      rw [hbe]
      convert hc using 1
      ext w
      rfl
    exact (extDeriv_fun_add (hBd p hp) (hαd p)).trans (by
      rw [hc', extDeriv_extDeriv_apply hα.contDiffAt htwo, add_zero])
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hF
  have hG1 (p : ℝ × E) : fderiv ℝ G p (1, 0) = (1, V (p.1, F p)) := by
    have he : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hc := (hG.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 he
    exact hc.unique ((hasDerivAt_id p.1).prodMk (hd p.1 p.2))
  have hG2 (t : ℝ) (x u : E) :
      fderiv ℝ G (t, x) (0, u) = (0, fderiv ℝ (fun y ↦ F (t, y)) x u) := by
    let L : E →L[ℝ] (ℝ × E) := ContinuousLinearMap.inr ℝ ℝ E
    have he : HasFDerivAt (fun y : E ↦ (t, y)) L x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hc := (hG.differentiable (by simp) (t, x)).hasFDerivAt.comp x he
    have hF' : DifferentiableAt ℝ (fun y ↦ F (t, y)) x :=
      (hF.differentiable (by simp) (t, x)).comp x he.differentiableAt
    have hh := (hasFDerivAt_const t x).prodMk hF'.hasFDerivAt
    exact congrArg (fun K : E →L[ℝ] ℝ × E ↦ K u) (hc.unique hh)
  have hAd (p : ℝ × E) (hp : p.2 ∈ U) : DifferentiableAt ℝ A p :=
    ((hΩd (G p) (hmap p.1 hp)).comp p (hG.differentiable (by simp) p)).continuousAlternatingMapCompContinuousLinearMap
        ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)
  have hAc (p : ℝ × E) (hp : p.2 ∈ U) : extDeriv A p = 0 := by
    have he := extDeriv_pullback (hΩd (G p) (hmap p.1 hp)) hG.contDiffAt htwo
    rw [hΩclosed (G p) (hmap p.1 hp)] at he
    convert he using 1
    ext w
    rfl
  have hAh (p : ℝ × E) (hp : p.2 ∈ U) (w : ℝ × E) : A p ![(1, 0), w] = 0 := by
    let b := fderiv ℝ G p w
    let a : ℝ × E := (1, V (p.1, F p))
    have haw : Ω (G p) ![a, b] = 0 := by
      have he := hV p.1 (F p) (hmap p.1 hp) b.2
      change (σ (F p)).compContinuousLinearMap P ![a, b] + extDeriv α (G p) ![a, b] = 0
      rw [form_comp_pair]
      rw [hdα, show a.1 = 1 from rfl, mul_one]
      change σ (F p) ![V (p.1, F p), b.2] + _ = _
      rw [he]
      have hb : b = b.1 • ((1 : ℝ), (0 : E)) + (0, b.2) := by ext <;> simp
      have ha : a = ((1 : ℝ), (0 : E)) + (0, V (p.1, F p)) := by ext <;> simp [a]
      have hv0 := hV p.1 (F p) (hmap p.1 hp) (V (p.1, F p))
      have hzero : fderiv ℝ H (G p) (0, V (p.1, F p)) = 0 := by
        change fderiv ℝ H (p.1, F p) (0, V (p.1, F p)) = 0
        rw [← hv0]
        exact (σ (F p)).map_eq_zero_of_eq _ (by rfl) (by decide : (0 : Fin 2) ≠ 1)
      have hda : fderiv ℝ H (G p) a = fderiv ℝ H (G p) (1, 0) := by
        rw [ha, map_add, hzero, add_zero]
      have hdb : fderiv ℝ H (G p) b =
          b.1 * fderiv ℝ H (G p) (1, 0) + fderiv ℝ H (G p) (0, b.2) := by
        conv_lhs => rw [hb]
        rw [map_add, map_smul, smul_eq_mul]
      change fderiv ℝ H (G p) (0, b.2) +
        (fderiv ℝ H (G p) a * b.1 - fderiv ℝ H (G p) b) = 0
      rw [hda, hdb]
      ring
    change (Ω (G p)).compContinuousLinearMap (fderiv ℝ G p) ![(1, 0), w] = 0
    rw [form_comp_pair, hG1]
    exact haw
  have hAs (t : ℝ) (x u v : E) :
      A (t, x) ![(0, u), (0, v)] =
        σ (F (t, x)) ![fderiv ℝ (fun y ↦ F (t, y)) x u,
          fderiv ℝ (fun y ↦ F (t, y)) x v] := by
    change (Ω (G (t, x))).compContinuousLinearMap (fderiv ℝ G (t, x)) ![(0, u), (0, v)] = _
    rw [form_comp_pair, hG2, hG2]
    change (σ (F (t, x))).compContinuousLinearMap P ![(0, _), (0, _)] +
      extDeriv α _ ![(0, _), (0, _)] = _
    rw [form_comp_pair, hdα]
    simp [P]
  intro t x hx u v
  simp only
  have he := closed_horizontal_constant hU hAd hAc hAh hx u v t 0
  rw [hAs, hAs] at he
  have hfid : (fun y ↦ F (0, y)) = id := funext h0
  simpa only [hfid, fderiv_fun_id, ContinuousLinearMap.id_apply, h0] using he

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma compact_hamiltonian_flow {U : Set E} (hU : IsOpen U)
    {σ : E → E [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ U)
    (hclosed : ∀ x ∈ U, extDeriv σ x = 0)
    (hnd : ∀ x ∈ U, ∀ u, (∀ v, σ x ![u, v] = 0) → u = 0)
    {H : ℝ × E → ℝ} (hH : ContDiff ℝ ∞ H) (hc : HasCompactSupport H)
    (hs : tsupport H ⊆ Prod.snd ⁻¹' U) :
    ∃ V F J : ℝ × E → E,
      (∀ t x, x ∈ U → ∀ u, σ x ![V (t, x), u] = fderiv ℝ H (t, x) (0, u)) ∧
      ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ J ∧
      (∀ x, F (0, x) = x) ∧
      (∀ t, LeftInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x))) ∧
      (∀ t, RightInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x))) ∧
      (∀ t x, x ∉ Prod.snd '' tsupport H → F (t, x) = x) ∧
      (∀ t, MapsTo (fun x ↦ F (t, x)) U U) ∧
      (∀ t x, x ∈ U → ∀ u v,
        let D := fderiv ℝ (fun y ↦ F (t, y)) x
        σ (F (t, x)) ![D u, D v] = σ x ![u, v]) ∧
      ∀ t₁ : ℝ, 0 ≤ t₁ → ∀ γ : ℝ → E,
        ContinuousOn γ (Icc 0 t₁) →
        (∀ t ∈ Ico 0 t₁, HasDerivWithinAt γ (V (t, γ t)) (Ici t) t) →
        γ t₁ = F (t₁, γ 0) := by
  obtain ⟨V, hV, hVc, hVs, hHam⟩ := cutoff_hamiltonianField hU hσ hnd hH hc hs
  obtain ⟨F, J, hF, hJ, h0, hd, hJF, hFJ, hfix, hmap, huniq⟩ :=
    compact_time_flow hV hVc (U := Prod.snd '' tsupport H) fun p hp ↦
      mem_image_of_mem Prod.snd (hVs hp)
  have hSU : Prod.snd '' tsupport H ⊆ U := image_subset_iff.mpr hs
  have hmaps (t : ℝ) : MapsTo (fun x ↦ F (t, x)) U U := by
    intro x hx
    by_cases hx' : x ∈ Prod.snd '' tsupport H
    · exact hSU (hmap t hx')
    · change F (t, x) ∈ U
      rwa [hfix t x hx']
  exact ⟨V, F, J, hHam, hF, hJ, h0, hJF, hFJ, hfix, hmaps,
    hamiltonian_flow_preserves hU hσ hclosed hH hHam hF h0 hd hmaps, huniq⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma formFlat_self (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (u : E) : formFlat σ u u = 0 := by
  rw [formFlat_apply]
  exact σ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private lemma formFlat_swap (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (u v : E) :
    formFlat σ u v = -formFlat σ v u := by
  have h := formFlat_self σ (u + v)
  simp only [map_add, ContinuousLinearMap.add_apply, formFlat_self, zero_add, add_zero] at h
  linarith

private lemma symplectic_linear_invertible (σ : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ u, (∀ v, formFlat σ u v = 0) → u = 0)
    {A : E →L[ℝ] E} (hA : ∀ u v, formFlat σ (A u) (A v) = formFlat σ u v) :
    A.IsInvertible := by
  have hi : Injective A := by
    apply (LinearMap.ker_eq_bot (f := A.toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    change A u = 0 at hu
    exact hnd u (fun v ↦ by rw [← hA, hu, map_zero, ContinuousLinearMap.zero_apply])
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap
    ⟨hi, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi⟩).toContinuousLinearEquiv,
    rfl⟩

private noncomputable def transvection (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (w : E) (s : ℝ) :
    E →L[ℝ] E := ContinuousLinearMap.id ℝ E + s • (formFlat σ w).smulRight w

private lemma transvection_apply (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (w : E) (s : ℝ) (x : E) :
    transvection σ w s x = x + (s * formFlat σ w x) • w := by
  simp [transvection, smul_smul]

private lemma transvection_preserves (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (w : E) (s : ℝ) (u v : E) :
    formFlat σ (transvection σ w s u) (transvection σ w s v) = formFlat σ u v := by
  simp only [transvection_apply, map_add, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, formFlat_self, smul_eq_mul, mul_zero, add_zero]
  rw [formFlat_swap σ u w]
  ring

private lemma transvection_moveto (σ : E [⋀^Fin 2]→L[ℝ] ℝ) {x y : E}
    (h : formFlat σ (y - x) x ≠ 0) :
    transvection σ (y - x) ((formFlat σ (y - x) x)⁻¹) x = y := by
  rw [transvection_apply, inv_mul_cancel₀ h, one_smul]; abel

private lemma transvection_path (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (w : E) (s : ℝ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ transvection σ w (t * s)) :=
  contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)

private lemma symplectic_enlarge_fixed (σ : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ u, (∀ v, formFlat σ u v = 0) → u = 0)
    {A : E →L[ℝ] E} (hA : ∀ u v, formFlat σ (A u) (A v) = formFlat σ u v)
    (hne : A ≠ ContinuousLinearMap.id ℝ E) :
    ∃ Q : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ Q ∧ Q 0 = ContinuousLinearMap.id ℝ E ∧
      (∀ t u v, formFlat σ (Q t u) (Q t v) = formFlat σ u v) ∧
      (A.toLinearMap - LinearMap.id).ker <
        (((Q 1).comp A).toLinearMap - LinearMap.id).ker := by
  let W := formFlat σ
  have hperp (y z : E) (hz : A z = z) : W (y - A y) z = 0 := by
    change formFlat σ (y - A y) z = 0
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    have he := hA y z
    rw [hz] at he
    exact sub_eq_zero.mpr he.symm
  have build {Q : ℝ → E →L[ℝ] E} (hQ : ContDiff ℝ ∞ Q)
      (hQ0 : Q 0 = ContinuousLinearMap.id ℝ E)
      (hQσ : ∀ t u v, W (Q t u) (Q t v) = W u v)
      (hQf : ∀ z, A z = z → Q 1 z = z) {x : E} (hx : A x ≠ x)
      (hQx : Q 1 (A x) = x) :
      ∃ Q : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ Q ∧ Q 0 = ContinuousLinearMap.id ℝ E ∧
        (∀ t u v, W (Q t u) (Q t v) = W u v) ∧
        (A.toLinearMap - LinearMap.id).ker <
          (((Q 1).comp A).toLinearMap - LinearMap.id).ker := by
    refine ⟨Q, hQ, hQ0, hQσ, lt_of_le_not_ge ?_ ?_⟩
    · intro z hz
      change A z - z = 0 at hz
      change Q 1 (A z) - z = 0
      rw [sub_eq_zero] at hz ⊢
      rw [hz, hQf z hz]
    · intro h
      have hzx : x ∈ (((Q 1).comp A).toLinearMap - LinearMap.id).ker := sub_eq_zero.mpr hQx
      exact hx (sub_eq_zero.mp (h hzx))
  by_cases hn : ∃ x, W (A x) x ≠ 0
  · obtain ⟨x, hx⟩ := hn
    let w := x - A x
    have hb : W w (A x) ≠ 0 := by
      change formFlat σ (x - A x) (A x) ≠ 0
      rw [map_sub, ContinuousLinearMap.sub_apply, formFlat_self, sub_zero, formFlat_swap σ x]
      exact neg_ne_zero.mpr hx
    let s := (W w (A x))⁻¹
    exact build (transvection_path σ w s) (by simp [transvection])
      (fun t ↦ transvection_preserves σ w (t * s))
      (fun z hz ↦ by rw [transvection_apply, hperp x z hz, mul_zero, zero_smul, add_zero])
      (fun he ↦ hx (show formFlat σ (A x) x = 0 from he.symm ▸ formFlat_self σ x))
      (by simpa only [one_mul] using transvection_moveto σ hb)
  · push_neg at hn
    have hadj (x y : E) : W (A x) y = W x (A y) := by
      have he := hn (x + y)
      dsimp only [W] at he ⊢
      simp only [map_add, ContinuousLinearMap.add_apply, hn, W, zero_add, add_zero] at he
      rw [formFlat_swap σ (A y) x] at he
      linarith
    have hsq (x : E) : A (A x) = x := by
      apply sub_eq_zero.mp
      apply hnd
      intro y
      rw [map_sub, ContinuousLinearMap.sub_apply, sub_eq_zero]
      exact (hadj (A x) y).trans (hA x y)
    obtain ⟨u, hu⟩ : ∃ u, A u ≠ u := by
      by_contra! hh
      exact hne (ContinuousLinearMap.ext hh)
    let x := u - A u
    have hx : x ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
    have hax : A x = -x := by
      simp [x, hsq]
    have hneq : A x ≠ x := by
      intro h
      have he : (2 : ℝ) • x = 0 := by
        have he' : -x = x := hax.symm.trans h
        rw [two_smul]
        calc x + x = -x + x := congrArg (fun y ↦ y + x) he'.symm
             _ = 0 := neg_add_cancel x
      exact hx ((smul_eq_zero.mp he).resolve_left (by norm_num))
    obtain ⟨v, hv⟩ : ∃ v, W x v ≠ 0 := by
      by_contra! h
      exact hx (hnd x h)
    let y := v - A v
    have hxy : W x y ≠ 0 := by
      change formFlat σ x (v - A v) ≠ 0
      rw [map_sub, ← hadj, hax, map_neg, ContinuousLinearMap.neg_apply, sub_neg_eq_add]
      exact fun he ↦ hv (by dsimp only [W]; linarith)
    let w₁ := y - A x
    let w₂ := x - y
    have hw₁ : W w₁ (A x) ≠ 0 := by
      change formFlat σ (y - A x) (A x) ≠ 0
      rw [map_sub, ContinuousLinearMap.sub_apply, formFlat_self, sub_zero, hax,
        map_neg, formFlat_swap σ y x, neg_neg]
      exact hxy
    have hw₂ : W w₂ y ≠ 0 := by
      change formFlat σ (x - y) y ≠ 0
      simp only [map_sub, ContinuousLinearMap.sub_apply, formFlat_self, sub_zero]
      exact hxy
    let s₁ := (W w₁ (A x))⁻¹
    let s₂ := (W w₂ y)⁻¹
    let Q (t : ℝ) := (transvection σ w₂ (t * s₂)).comp (transvection σ w₁ (t * s₁))
    have hQ : ContDiff ℝ ∞ Q :=
      (transvection_path σ w₂ s₂).clm_comp (transvection_path σ w₁ s₁)
    refine build hQ (by simp [Q, transvection]) (fun t a b ↦ ?_) (fun z hz ↦ ?_) hneq ?_
    · dsimp only [Q, ContinuousLinearMap.comp_apply, W]
      rw [transvection_preserves, transvection_preserves]
    · have h₁ : W w₁ z = 0 := by
        change formFlat σ (y - A x) z = 0
        rw [hax, sub_neg_eq_add, map_add, ContinuousLinearMap.add_apply, hperp v z hz,
          hperp u z hz, add_zero]
      have h₂ : W w₂ z = 0 := by
        change formFlat σ (x - y) z = 0
        rw [map_sub, ContinuousLinearMap.sub_apply, hperp u z hz, hperp v z hz, sub_zero]
      change formFlat σ w₁ z = 0 at h₁
      change formFlat σ w₂ z = 0 at h₂
      simp only [Q, ContinuousLinearMap.comp_apply, transvection_apply, h₁, h₂,
        mul_zero, zero_smul, add_zero]
    · dsimp only [Q, ContinuousLinearMap.comp_apply]
      rw [one_mul, one_mul, transvection_moveto σ hw₁, transvection_moveto σ hw₂]

private lemma smooth_symplectic_linear_path (σ : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ u, (∀ v, formFlat σ u v = 0) → u = 0)
    {A : E →L[ℝ] E} (hA : ∀ u v, formFlat σ (A u) (A v) = formFlat σ u v) :
    ∃ L : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ L ∧
      L 0 = ContinuousLinearMap.id ℝ E ∧ L 1 = A ∧
      ∀ t u v, formFlat σ (L t u) (L t v) = formFlat σ u v := by
  let defect (B : E →L[ℝ] E) :=
    Module.finrank ℝ E - Module.finrank ℝ (B.toLinearMap - LinearMap.id).ker
  suffices ∀ m : ℕ, ∀ B : E →L[ℝ] E, defect B = m →
      (∀ u v, formFlat σ (B u) (B v) = formFlat σ u v) →
      ∃ L : ℝ → E →L[ℝ] E, ContDiff ℝ ∞ L ∧
        L 0 = ContinuousLinearMap.id ℝ E ∧ L 1 = B ∧
        ∀ t u v, formFlat σ (L t u) (L t v) = formFlat σ u v from
    this (defect A) A rfl hA
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B hm hB
    by_cases hB0 : B = ContinuousLinearMap.id ℝ E
    · subst B
      exact ⟨fun _ ↦ ContinuousLinearMap.id ℝ E, contDiff_const, rfl, rfl, fun _ _ _ ↦ rfl⟩
    obtain ⟨Q, hQ, hQ0, hQσ, hlt⟩ := symplectic_enlarge_fixed σ hnd hB hB0
    let C := (Q 1).comp B
    have hC : ∀ u v, formFlat σ (C u) (C v) = formFlat σ u v := fun u v ↦
      (hQσ 1 (B u) (B v)).trans (hB u v)
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    have hle : Module.finrank ℝ (C.toLinearMap - LinearMap.id).ker ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    have hd : defect C < m := by
      rw [← hm]
      dsimp only [defect]
      change Module.finrank ℝ (B.toLinearMap - LinearMap.id).ker <
        Module.finrank ℝ (C.toLinearMap - LinearMap.id).ker at hlt'
      omega
    obtain ⟨P, hP, hP0, hP1, hPσ⟩ := ih (defect C) hd C rfl hC
    let R (t : ℝ) := ContinuousLinearMap.inverse (Q t)
    have hRi (t : ℝ) (u : E) : R t (Q t u) = u := by
      obtain ⟨e, he⟩ := symplectic_linear_invertible σ hnd (hQσ t)
      change ContinuousLinearMap.inverse (Q t) (Q t u) = u
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.symm_apply_apply u
    have hRj (t : ℝ) (u : E) : Q t (R t u) = u := by
      obtain ⟨e, he⟩ := symplectic_linear_invertible σ hnd (hQσ t)
      change Q t (ContinuousLinearMap.inverse (Q t) u) = u
      rw [← he, ContinuousLinearMap.inverse_equiv]
      exact e.apply_symm_apply u
    have hR : ContDiff ℝ ∞ R := by
      rw [contDiff_iff_contDiffAt]
      intro t
      exact ((symplectic_linear_invertible σ hnd (hQσ t)).contDiffAt_map_inverse.comp t
        hQ.contDiffAt)
    refine ⟨fun t ↦ (R t).comp (P t), hR.clm_comp hP, ?_, ?_, ?_⟩
    · apply ContinuousLinearMap.ext
      intro u
      simpa only [ContinuousLinearMap.comp_apply, hP0, ContinuousLinearMap.id_apply, hQ0]
        using hRi 0 u
    · apply ContinuousLinearMap.ext
      intro u
      simpa only [ContinuousLinearMap.comp_apply, hP1, C] using hRi 1 (B u)
    · intro t u v
      change formFlat σ (R t (P t u)) (R t (P t v)) = _
      rw [← hQσ t (R t (P t u)) (R t (P t v)), hRj, hRj, hPσ]

end
section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private lemma smooth_parameter_integral {f : ℝ × E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : E ↦ ∫ s in (0 : ℝ)..1, f (s, p)) ∧
    ∀ p u, fderiv ℝ (fun q : E ↦ ∫ s in (0 : ℝ)..1, f (s, q)) p u =
      ∫ s in (0 : ℝ)..1, fderiv ℝ f (s, p) (0, u) := by
  let L := ContinuousMap.evalCLM ℝ (1 : unitInterval) ∘L (curvePrimitive (E := F))
  let R := ContinuousLinearMap.inr ℝ ℝ E
  let P : E →L[ℝ] C(unitInterval, ℝ × E) := (ContinuousLinearMap.const ℝ unitInterval).comp R
  let W : C(unitInterval, ℝ × E) :=
    ⟨fun s ↦ ((s : ℝ), 0), continuous_subtype_val.prodMk continuous_const⟩
  let B (p : E) := W + P p
  have hB (p : E) : HasFDerivAt B P p := P.hasFDerivAt.const_add W
  have hBc : ContDiff ℝ ∞ B := contDiff_const.add P.contDiff
  have he (g : ℝ → F) (hg : Continuous g) :
      L ⟨fun s : unitInterval ↦ g s, hg.comp continuous_subtype_val⟩ =
        ∫ s in (0 : ℝ)..1, g s := by
    change (∫ s in (0 : ℝ)..1, g (projIcc 0 1 zero_le_one s : ℝ)) = _
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le zero_le_one] at hs
    rw [projIcc_of_mem zero_le_one hs]
  have he' : (fun p ↦ L (postcompose f hf.continuous (B p))) =
      fun p ↦ ∫ s in (0 : ℝ)..1, f (s, p) := by
    funext p
    convert he (fun s ↦ f (s, p)) (hf.continuous.comp (continuous_id.prodMk continuous_const)) using 2
    ext s
    simp [postcompose, B, P, W, R, ContinuousMap.comp_apply]
  rw [← he']
  refine ⟨L.contDiff.comp ((postcompose_contDiff hf).comp hBc), ?_⟩
  intro p u
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have hd := L.hasFDerivAt.comp p ((postcompose_hasFDerivAt hf1 (B p)).comp p (hB p))
  change fderiv ℝ (⇑L ∘ postcompose f _ ∘ B) p u = _
  rw [hd.fderiv]
  change L (pointwiseApply (postcompose (fderiv ℝ f) (hf1.continuous_fderiv (by simp))
    (B p)) (P u)) = _
  have hg : Continuous (fun s : ℝ ↦ fderiv ℝ f (s, p) (0, u)) :=
    ((hf1.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_apply continuous_const
  convert he (fun s : ℝ ↦ fderiv ℝ f (s, p) (0, u)) hg using 2
  ext s
  simp [pointwiseApply_apply, postcompose, B, P, W, R, ContinuousMap.comp_apply]

private lemma smooth_rescaling {g : E → F} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) :
    ∃ G : ℝ × E → F, ContDiff ℝ ∞ G ∧
      (∀ x, G (0, x) = fderiv ℝ g 0 x) ∧
      ∀ t x, t ≠ 0 → G (t, x) = t⁻¹ • g (t • x) := by
  let f (p : ℝ × (ℝ × E)) := fderiv ℝ g ((p.1 * p.2.1) • p.2.2) p.2.2
  have hf : ContDiff ℝ ∞ f :=
    ((hg.fderiv_right (by simp)).comp ((contDiff_fst.mul contDiff_snd.fst).smul
      contDiff_snd.snd)).clm_apply contDiff_snd.snd
  let G (p : ℝ × E) := ∫ s in (0 : ℝ)..1, f (s, p)
  refine ⟨G, (smooth_parameter_integral hf).1, ?_, ?_⟩
  · intro x
    simp [G, f, intervalIntegral.integral_const]
  · intro t x ht
    have h (s : ℝ) : HasDerivAt (fun r : ℝ ↦ g ((r * t) • x))
        (t • f (s, (t, x))) s := by
      have harg : HasDerivAt (fun r : ℝ ↦ (r * t) • x) (t • x) s :=
        ((hasDerivAt_id s).mul_const t).smul_const x |>.congr_deriv (by simp)
      simpa only [f, map_smul, Function.comp_def] using
        (hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s harg
    have hc : Continuous (fun s : ℝ ↦ t • f (s, (t, x))) := 
      hf.continuous.comp (continuous_id.prodMk continuous_const) |>.const_smul t
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ h s) (hc.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_smul, one_mul, zero_mul, zero_smul, hg0, sub_zero] at he
    change t • G (t, x) = g (t • x) at he
    rw [← he, inv_smul_smul₀ ht]

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma symplectic_germ_path (σ : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ u, (∀ v, formFlat σ u v = 0) → u = 0)
    {g : E → E} (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0)
    {U : Set E} (hU : IsOpen U) (hU0 : (0 : E) ∈ U)
    (hgi : InjOn g U)
    (hgσ : ∀ x ∈ U, ∀ u v, formFlat σ (fderiv ℝ g x u) (fderiv ℝ g x v) = formFlat σ u v) :
    ∃ (r : ℝ), 0 < r ∧ ball 0 r ⊆ U ∧
      ∃ F : ℝ × E → E, ContDiff ℝ ∞ F ∧ (∀ t, F (t, 0) = 0) ∧
        (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = g x) ∧
        ∀ t ∈ Ioo (-1 : ℝ) 2, MapsTo (fun x ↦ F (t, x)) (ball 0 r) U ∧
          InjOn (fun x ↦ F (t, x)) (ball 0 r) ∧
          ∀ x ∈ ball 0 r, ∀ u v,
            let D := fderiv ℝ (fun y ↦ F (t, y)) x
            formFlat σ (D u) (D v) = formFlat σ u v := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := fderiv ℝ g 0
  obtain ⟨L, hL, hL0, hL1, hLσ⟩ := smooth_symplectic_linear_path σ hnd (hgσ 0 hU0)
  let R (t : ℝ) := ContinuousLinearMap.inverse (L (1 - t))
  have hRi (t : ℝ) (u : E) : R t (L (1 - t) u) = u := by
    obtain ⟨e, he⟩ := symplectic_linear_invertible σ hnd (hLσ (1 - t))
    change ContinuousLinearMap.inverse (L (1 - t)) (L (1 - t) u) = u
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply u
  have hRj (t : ℝ) (u : E) : L (1 - t) (R t u) = u := by
    obtain ⟨e, he⟩ := symplectic_linear_invertible σ hnd (hLσ (1 - t))
    change L (1 - t) (ContinuousLinearMap.inverse (L (1 - t)) u) = u
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply u
  have hR : ContDiff ℝ ∞ R := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact ((symplectic_linear_invertible σ hnd (hLσ (1 - t))).contDiffAt_map_inverse.comp t
      (hL.comp (contDiff_const.sub contDiff_id)).contDiffAt)
  have hRσ (t : ℝ) (u v : E) : formFlat σ (R t u) (R t v) = formFlat σ u v := by
    rw [← hLσ (1 - t) (R t u) (R t v), hRj, hRj]
  obtain ⟨G, hG, hG0, hGt⟩ := smooth_rescaling hg hg0
  let F (p : ℝ × E) := G (p.1, R p.1 p.2)
  have hF : ContDiff ℝ ∞ F :=
    hG.comp (contDiff_fst.prodMk ((hR.comp contDiff_fst).clm_apply contDiff_snd))
  have hFz (t : ℝ) : F (t, 0) = 0 := by
    by_cases ht : t = 0
    · subst t
      simp [F, hG0]
    · simp [F, hGt t _ ht, hg0]
  have hF0 (x : E) : F (0, x) = x := by
    simpa only [F, hG0, sub_zero, hL1, A] using hRj 0 x
  have hF1 (x : E) : F (1, x) = g x := by
    have h := hRj 1 x
    rw [sub_self, hL0, ContinuousLinearMap.id_apply] at h
    simp [F, hGt 1 _ one_ne_zero, h]
  let B (p : ℝ × E) := p.1 • R p.1 p.2
  have hB : Continuous B := continuous_fst.smul ((hR.continuous.comp continuous_fst).clm_apply continuous_snd)
  let V := F ⁻¹' U ∩ B ⁻¹' U
  have hVo : IsOpen V := (hU.preimage hF.continuous).inter (hU.preimage hB)
  have hVs : Icc (-1 : ℝ) 2 ×ˢ ({0} : Set E) ⊆ V := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    change x = 0 at hx
    subst x
    exact ⟨by simpa [hFz] using hU0, by simpa [B] using hU0⟩
  obtain ⟨P, Q, hPo, hQo, hP, hQ, hPQ⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hVo hVs
  obtain ⟨r, hr, hrQ⟩ := Metric.mem_nhds_iff.mp ((hQo.inter hU).mem_nhds
    ⟨hQ (mem_singleton 0), hU0⟩)
  have hsub (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) (x : E) (hx : x ∈ ball 0 r) :
      (t, x) ∈ V :=
    hPQ ⟨hP ⟨ht.1.le, ht.2.le⟩, (hrQ hx).1⟩
  refine ⟨r, hr, fun x hx ↦ (hrQ hx).2, F, hF, hFz, hF0, hF1, ?_⟩
  intro t ht
  refine ⟨fun x hx ↦ (hsub t ht x hx).1, ?_, ?_⟩
  · intro x hx y hy he
    by_cases htz : t = 0
    · simpa only [htz, hF0] using he
    · have h₁ : g (B (t, x)) = g (B (t, y)) := by
        change F (t, x) = F (t, y) at he
        simp only [F, hGt t _ htz] at he
        simpa only [smul_smul, mul_inv_cancel₀ htz, one_smul] using (congrArg (fun z ↦ t • z) he)
      have h₂ := hgi (hsub t ht x hx).2 (hsub t ht y hy).2 h₁
      have h₃ : R t x = R t y := by
        simpa only [B, smul_smul, inv_mul_cancel₀ htz, one_smul] using
          (congrArg (fun z ↦ t⁻¹ • z) h₂)
      simpa only [hRj] using congrArg (L (1 - t)) h₃
  · intro x hx u v
    by_cases htz : t = 0
    · subst t
      have he : (fun y ↦ F (0, y)) = id := funext hF0
      simp only [he, fderiv_id, ContinuousLinearMap.id_apply]
    · let D := fderiv ℝ g (B (t, x))
      have hd (z : E) : fderiv ℝ (fun y ↦ F (t, y)) x z = D (R t z) := by
        let C : E →L[ℝ] E := t • R t
        have hc : (fun y ↦ F (t, y)) = fun y ↦ t⁻¹ • g (C y) := by
          funext y
          exact hGt t (R t y) htz
        have h := (((hg.differentiable (by simp) (C x)).hasFDerivAt.comp x
          C.hasFDerivAt)).const_smul t⁻¹
        change HasFDerivAt (fun y ↦ t⁻¹ • g (C y)) _ x at h
        rw [hc, h.fderiv]
        change t⁻¹ • D (t • R t z) = _
        rw [map_smul, inv_smul_smul₀ htz]
      dsimp only
      rw [hd, hd, hgσ _ (hsub t ht x hx).2, hRσ]

end

private lemma local_euclidean_inverse {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {g : E → F} (hg : ContDiffOn ℝ ∞ g U) {x : E} (hx : x ∈ U)
    (hi : ∀ y ∈ U, (fderiv ℝ g y).IsInvertible) :
    ∃ e : OpenPartialHomeomorph E F, (e : E → F) = g ∧ x ∈ e.source ∧
        e.source ⊆ U ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hc := (hg x hx).contDiffAt (hU.mem_nhds hx)
  obtain ⟨L, hL⟩ := hi x hx
  have hd : HasFDerivAt g (L : E →L[ℝ] F) x := by
    rw [hL]
    exact (hc.differentiableAt (by simp)).hasFDerivAt
  let e := hc.toOpenPartialHomeomorph g hd (by simp)
  have hxe := hc.mem_toOpenPartialHomeomorph_source hd (by simp)
  let r := e.restr U
  have hrs : r.source = e.source ∩ U := by simp [r, e.restr_source, hU.interior_eq]
  have hre : (r : E → F) = g := rfl
  refine ⟨r, hre, by rw [hrs]; exact ⟨hxe, hx⟩, by rw [hrs]; exact inter_subset_right, ?_⟩
  intro y hy
  have hz := r.map_target hy
  have hzu : r.symm y ∈ U := (hrs ▸ hz).2
  obtain ⟨K, hK⟩ := hi (r.symm y) hzu
  have hc' := (hg _ hzu).contDiffAt (hU.mem_nhds hzu)
  have hd' : HasFDerivAt g (K : E →L[ℝ] F) (r.symm y) := by
    rw [hK]
    exact (hc'.differentiableAt (by simp)).hasFDerivAt
  have hd'' : HasFDerivAt (r : E → F) (K : E →L[ℝ] F) (r.symm y) := hre ▸ hd'
  have hc'' : ContDiffAt ℝ ∞ (r : E → F) (r.symm y) := hre ▸ hc'
  exact (r.contDiffAt_symm hy hd'' hc'').contDiffWithinAt

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma radial_spatial_primitive {U : Set (ℝ × E)}
    {a : ℝ × E → E →L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a)
    (hsym : ∀ p ∈ U, ∀ u v, fderiv ℝ a p (0, u) v = fderiv ℝ a p (0, v) u) :
    ∃ H : ℝ × E → ℝ, ContDiff ℝ ∞ H ∧
      ∀ t x, (∀ s ∈ Icc (0 : ℝ) 1, (t, s • x) ∈ U) → ∀ u,
        fderiv ℝ H (t, x) (0, u) = a (t, x) u := by
  let f (p : ℝ × (ℝ × E)) := a (p.2.1, p.1 • p.2.2) p.2.2
  have hf : ContDiff ℝ ∞ f :=
    (ha.comp (contDiff_snd.fst.prodMk (contDiff_fst.smul contDiff_snd.snd))).clm_apply
      contDiff_snd.snd
  obtain ⟨hH, hdH⟩ := smooth_parameter_integral hf
  refine ⟨_, hH, ?_⟩
  intro t x hx u
  rw [hdH]
  let v (s : ℝ) := s * a (t, s • x) u
  let b (s : ℝ) := a (t, s • x) u + s * fderiv ℝ a (t, s • x) (0, x) u
  have harg (s : ℝ) : HasDerivAt (fun r : ℝ ↦ (t, r • x)) (0, x) s := by
    simpa only [id_eq, one_smul] using (hasDerivAt_const s t).prodMk ((hasDerivAt_id s).smul_const x)
  have hv (s : ℝ) : HasDerivAt v (b s) s := by
    have hal := (ha.differentiable (by simp) (t, s • x)).hasFDerivAt
    let L := ContinuousLinearMap.apply ℝ ℝ u
    have he := (L.hasFDerivAt.comp (t, s • x) hal).comp_hasDerivAt s (harg s)
    have h := (hasDerivAt_id s).mul he
    change HasDerivAt v _ s at h
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      one_mul, id_eq, b, L] using h
  have hb : Continuous b := by
    have hg : Continuous (fun s : ℝ ↦ (t, s • x)) :=
      continuous_const.prodMk (continuous_id.smul continuous_const)
    exact ((ha.continuous.comp hg).clm_apply continuous_const).add
      (continuous_id.mul ((((ha.fderiv_right (by simp) : ContDiff ℝ ∞ (fderiv ℝ a))).continuous.comp
        hg).clm_apply continuous_const |>.clm_apply continuous_const))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hv s) (hb.intervalIntegrable 0 1)
  calc
    _ = ∫ s in (0 : ℝ)..1, b s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      let p : ℝ × (ℝ × E) := (s, (t, x))
      let d : ℝ × (ℝ × E) := (0, (0, u))
      have ha' := (ha.differentiable (by simp) (t, s • x)).hasFDerivAt
      have hcl := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
      have hp := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p.2)).comp p
        (hasFDerivAt_snd (𝕜 := ℝ) (p := p))).prodMk hcl
      have hfd := (ha'.comp p hp).clm_apply
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p.2)).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
      change fderiv ℝ f p d = _
      change HasFDerivAt f _ p at hfd
      rw [hfd.fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.flip_apply, smul_apply, Function.comp_apply]
      change a (t, s • x) u + fderiv ℝ a (t, s • x) (0, s • u + 0 • x) x = b s
      rw [zero_smul, add_zero]
      have hdu : ((0, s • u) : ℝ × E) = s • ((0, u) : ℝ × E) := by simp
      rw [hdu, map_smul, smul_apply, hsym (t, s • x) (hx s hs) u x]
      rfl
    _ = _ := by simpa [v] using hFTC

set_option maxHeartbeats 1000000 in
private lemma closed_form_mixed_derivative {U : Set (ℝ × E)} (hU : IsOpen U)
    {A : ℝ × E → (ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ}
    (hA : Differentiable ℝ A)
    {a : ℝ × E → E →L[ℝ] ℝ} (ha : ContDiff ℝ ∞ a)
    (haA : ∀ p b, a p b = A p ![(1, 0), (0, b)])
    (hclosed : ∀ p ∈ U, extDeriv A p = 0)
    (hconst : ∀ u v : E, ∃ c, ∀ p ∈ U, A p ![(0, u), (0, v)] = c) :
    ∀ p ∈ U, ∀ u v, fderiv ℝ a p (0, u) v = fderiv ℝ a p (0, v) u := by
  intro p hp u v
  let w : Fin 3 → ℝ × E := ![(1, 0), (0, u), (0, v)]
  have hw0 : (0 : Fin 3).removeNth w = ![(0, u), (0, v)] := by
    funext i; fin_cases i <;> rfl
  have hw1 : (1 : Fin 3).removeNth w = ![(1, 0), (0, v)] := by
    funext i; fin_cases i <;> rfl
  have hw2 : (2 : Fin 3).removeNth w = ![(1, 0), (0, u)] := by
    funext i; fin_cases i <;> rfl
  obtain ⟨c, hc⟩ := hconst u v
  have hzero : fderiv ℝ (fun q ↦ A q ![(0, u), (0, v)]) p = 0 := by
    have he : (fun q ↦ A q ![(0, u), (0, v)]) =ᶠ[𝓝 p] fun _ ↦ c := by
      filter_upwards [hU.mem_nhds hp] with q hq using hc q hq
    rw [he.fderiv_eq]
    exact fderiv_const_apply c
  have hentry (b : E) (d : ℝ × E) :
      fderiv ℝ (fun q ↦ A q ![(1, 0), (0, b)]) p d = fderiv ℝ a p d b := by
    let L := ContinuousLinearMap.apply ℝ ℝ b
    have h := L.hasFDerivAt.comp p (ha.differentiable (by simp) p).hasFDerivAt
    have he : (fun q ↦ A q ![(1, 0), (0, b)]) = L ∘ a := by
      funext q
      exact (haA q b).symm
    rw [he, h.fderiv]
    rfl
  have he := extDeriv_apply (hA p) w
  rw [hclosed p hp, Fin.sum_univ_three, hw0, hw1, hw2, hzero, hentry, hentry] at he
  simp [w] at he
  linarith

end

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma smooth_inverse_on_image {g : E → E} (hg : ContDiff ℝ ∞ g)
    {D : Set E} (hD : IsOpen D) (hi : InjOn g D)
    (hd : ∀ x ∈ D, (fderiv ℝ g x).IsInvertible) :
    let W := g '' D
    let k := invFunOn g D
    IsOpen W ∧ ContDiffOn ℝ ∞ k W ∧ LeftInvOn k g D := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let W := g '' D
  let k := invFunOn g D
  have hloc (y : E) (hy : y ∈ W) :
      ∃ e : OpenPartialHomeomorph E E, (e : E → E) = g ∧
        y ∈ e.target ∧ e.target ⊆ W ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ EqOn k e.symm e.target := by
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨e, he, hex, heD, hec⟩ := local_euclidean_inverse hD hg.contDiffOn hx hd
    refine ⟨e, he, he ▸ e.map_source hex, ?_, hec, ?_⟩
    · intro p hp
      exact ⟨e.symm p, heD (e.map_target hp), (congrFun he _).symm.trans (e.right_inv hp)⟩
    · intro p hp
      have hsrc := heD (e.map_target hp)
      have hval : g (e.symm p) = p := (congrFun he _).symm.trans (e.right_inv hp)
      change invFunOn g D p = e.symm p
      calc
        _ = invFunOn g D (g (e.symm p)) := congrArg (invFunOn g D) hval.symm
        _ = _ := hi.leftInvOn_invFunOn hsrc
  have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun y hy ↦ by
    obtain ⟨e, _, hey, heW, _, _⟩ := hloc y hy
    exact Filter.mem_of_superset (e.open_target.mem_nhds hey) heW
  refine ⟨hW, ?_, hi.leftInvOn_invFunOn⟩
  intro y hy
  obtain ⟨e, _, hey, _, hec, he⟩ := hloc y hy
  have heq : k =ᶠ[𝓝 y] e.symm := by
    filter_upwards [e.open_target.mem_nhds hey] with z hz using he hz
  exact ((hec.contDiffAt (e.open_target.mem_nhds hey)).congr_of_eventuallyEq heq).contDiffWithinAt

private lemma constant_two_form_closed (σ : E [⋀^Fin 2]→L[ℝ] ℝ) (x : E) :
    extDeriv (fun _ : E ↦ σ) x = 0 := by
  rw [extDeriv, fderiv_const_apply, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]

private lemma coordinate_path_hamiltonian (σ : E [⋀^Fin 2]→L[ℝ] ℝ)
    (hnd : ∀ u, (∀ v, formFlat σ u v = 0) → u = 0)
    {U : Set E} (hU : IsOpen U) (hU0 : (0 : E) ∈ U)
    {r : ℝ} (hr : 0 < r) {F : ℝ × E → E} (hF : ContDiff ℝ ∞ F)
    (hFz : ∀ t, F (t, 0) = 0)
    (hpath : ∀ t ∈ Ioo (-1 : ℝ) 2, MapsTo (fun x ↦ F (t, x)) (ball 0 r) U ∧
       InjOn (fun x ↦ F (t, x)) (ball 0 r) ∧
       ∀ x ∈ ball 0 r, ∀ u v,
         let D := fderiv ℝ (fun y ↦ F (t, y)) x
         formFlat σ (D u) (D v) = formFlat σ u v) :
    ∃ H : ℝ × E → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ Prod.snd ⁻¹' U ∧
      ∃ η > (0 : ℝ), η ≤ r ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball (0 : E) η, ∀ u : E,
          fderiv ℝ H (t, F (t, x)) (0, u) = formFlat σ (fderiv ℝ F (t, x) (1, 0)) u := by
  let D := Ioo (-1 : ℝ) 2 ×ˢ ball (0 : E) r
  let G (p : ℝ × E) := (p.1, F p)
  have hDc : IsOpen D := isOpen_Ioo.prod isOpen_ball
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk hF
  have hGi : InjOn G D := by
    rintro ⟨t, x⟩ ht ⟨s, y⟩ hs h
    have he : t = s := congrArg Prod.fst h
    subst s
    exact Prod.ext rfl ((hpath t ht.1).2.1 ht.2 hs.2 (congrArg Prod.snd h))
  let M (p : ℝ × E) := fderiv ℝ (fun y ↦ F (p.1, y)) p.2
  have hM (p : ℝ × E) (u : E) : M p u = fderiv ℝ F p (0, u) := by
    have harg : HasFDerivAt (fun y : E ↦ (p.1, y)) (ContinuousLinearMap.inr ℝ ℝ E) p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have hd := (hF.differentiable (by simp) p).hasFDerivAt.comp p.2 harg
    change HasFDerivAt (fun y ↦ F (p.1, y)) _ p.2 at hd
    exact DFunLike.congr_fun hd.fderiv u
  have hDG (p d : ℝ × E) :
      fderiv ℝ G p d = (d.1, fderiv ℝ F p d) := by
    exact DFunLike.congr_fun ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
      (hF.differentiable (by simp) p).hasFDerivAt).fderiv d
  have hMi (p : ℝ × E) (hp : p ∈ D) : (M p).IsInvertible :=
    symplectic_linear_invertible σ hnd ((hpath p.1 hp.1).2.2 p.2 hp.2)
  have hGdi (p : ℝ × E) (hp : p ∈ D) : (fderiv ℝ G p).IsInvertible := by
    let L := fderiv ℝ G p
    obtain ⟨e, he⟩ := hMi p hp
    have hlin : Injective L := by
      rintro ⟨a, x⟩ ⟨b, y⟩ h
      change fderiv ℝ G p (a, x) = fderiv ℝ G p (b, y) at h
      rw [hDG, hDG] at h
      obtain rfl : a = b := congrArg Prod.fst h
      have h₁ := congrArg Prod.snd h
      dsimp only at h₁
      have h₂ : fderiv ℝ F p (0, x - y) = 0 := by
        rw [show ((0, x - y) : ℝ × E) = (a, x) - (a, y) from Prod.ext (sub_self a).symm rfl,
          map_sub, h₁, sub_self]
      rw [← hM, ← he] at h₂
      exact Prod.ext rfl (sub_eq_zero.mp (e.injective (h₂.trans (map_zero e).symm)))
    exact ⟨(LinearEquiv.ofBijective L.toLinearMap
      ⟨hlin, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp hlin⟩).toContinuousLinearEquiv, rfl⟩
  let W := G '' D
  let k := invFunOn G D
  obtain ⟨hW, hk, hkg⟩ := smooth_inverse_on_image hG hDc hGi hGdi
  change IsOpen W at hW
  change ContDiffOn ℝ ∞ k W at hk
  change LeftInvOn k G D at hkg
  let A (p : ℝ × E) := σ.compContinuousLinearMap (fderiv ℝ F p)
  have hA : Differentiable ℝ A := fun p ↦
    (differentiableAt_const σ).continuousAlternatingMapCompContinuousLinearMap
      ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p)
  have hclosed (p : ℝ × E) (_hp : p ∈ D) : extDeriv A p = 0 := by
    let B (_ : E) := σ
    have hBc : DifferentiableAt ℝ B (F p) := differentiableAt_const σ
    have htwo : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr le_top
    have he := extDeriv_pullback hBc (hF.contDiffAt (x := p)) htwo
    change extDeriv A p = _ at he
    rw [show extDeriv B (F p) = 0 from constant_two_form_closed σ (F p)] at he
    convert he using 1
    ext w
    rfl
  have hconst (u v : E) : ∃ c, ∀ p ∈ D, A p ![(0, u), (0, v)] = c := by
    refine ⟨formFlat σ u v, fun p hp ↦ ?_⟩
    rw [show A p ![(0, u), (0, v)] = σ ![fderiv ℝ F p (0, u), fderiv ℝ F p (0, v)]
      from form_comp_pair σ _ _ _, ← hM, ← hM, ← formFlat_apply]
    exact (hpath p.1 hp.1).2.2 p.2 hp.2 u v
  let a (p : ℝ × E) := (formFlat σ (fderiv ℝ F p (1, 0))).comp
    ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have ha : ContDiff ℝ ∞ a := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
    exact ((formFlat σ).contDiff.comp
      (hd.clm_apply (contDiff_const (c := ((1, 0) : ℝ × E))))).clm_comp
      (hd.clm_comp contDiff_const)
  have haA (p : ℝ × E) (u : E) : a p u = A p ![(1, 0), (0, u)] := by
    change formFlat σ (fderiv ℝ F p (1, 0)) (fderiv ℝ F p (0, u)) = _
    rw [formFlat_apply]
    exact (form_comp_pair σ _ _ _).symm
  have has := closed_form_mixed_derivative hDc hA ha haA hclosed hconst
  obtain ⟨P, hP, hPd⟩ := radial_spatial_primitive ha has
  have hPv (t : ℝ) (x : E) (hp : (t,x) ∈ D) (u : E) :
      fderiv ℝ P (t, x) (0, u) = formFlat σ (fderiv ℝ F (t, x) (1, 0)) (M (t,x) u) := by
    rw [hPd t x (fun s hs ↦ ⟨hp.1, ?_⟩) u]
    · change formFlat σ (fderiv ℝ F (t,x) (1,0)) (fderiv ℝ F (t,x) (0,u)) = _
      rw [← hM]
    · change s • x ∈ ball (0 : E) r
      have hx : x ∈ ball (0 : E) r := hp.2
      rw [mem_ball_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (norm_nonneg x)]
  let T := Icc (-1/4 : ℝ) (5/4)
  let V := W ∩ Prod.snd ⁻¹' U
  have hV : IsOpen V := hW.inter (hU.preimage continuous_snd)
  have hTV : T ×ˢ ({0} : Set E) ⊆ V := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    change x = 0 at hx
    subst x
    refine ⟨⟨(t, 0), ⟨⟨?_, ?_⟩, mem_ball_self hr⟩, ?_⟩, hU0⟩
    · exact (by norm_num : (-1 : ℝ) < -1/4).trans_le ht.1
    · exact ht.2.trans_lt (by norm_num)
    · simp [G, hFz]
  obtain ⟨B, C, hB, hC, hTB, h0C, hBC⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hV hTV
  obtain ⟨d, hd, hdC⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hC.mem_nhds (h0C (mem_singleton 0)))
  let θ : ContDiffBump (1/2 : ℝ) := ⟨2/3, 3/4, by norm_num, by norm_num⟩
  let χ : ContDiffBump (0 : E) := ⟨d/2, d, by positivity, by linarith⟩
  let H (p : ℝ × E) := (θ p.1 * χ p.2) * P (k p)
  let K := T ×ˢ closedBall (0 : E) d
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hKV : K ⊆ V := fun p hp ↦ hBC ⟨hTB hp.1, hdC hp.2⟩
  have hθ (t : ℝ) (ht : θ t ≠ 0) : t ∈ T := by
    have ht' : t ∈ support θ := ht
    rw [θ.support_eq, mem_ball, Real.dist_eq, abs_lt] at ht'
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have hHk : tsupport H ⊆ K := by
    refine closure_minimal (fun p hp ↦ ?_) hK.isClosed
    have ht : θ p.1 ≠ 0 := fun h ↦ hp (by simp [H, h])
    have hx : χ p.2 ≠ 0 := fun h ↦ hp (by simp [H, h])
    exact ⟨hθ p.1 ht, ball_subset_closedBall (χ.support_eq ▸ hx)⟩
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ W
    · exact ((θ.contDiff.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)).contDiffAt.mul
        (hP.contDiffAt.comp p (hk.contDiffAt (hW.mem_nhds hp)))
    · have hp' : p ∉ tsupport H := fun h ↦ hp ((hKV (hHk h)).1)
      exact contDiffAt_const.congr_of_eventuallyEq (by
        filter_upwards [(isClosed_tsupport H).isOpen_compl.mem_nhds hp'] with q hq
        exact notMem_support.mp (fun hh ↦ hq (subset_tsupport _ hh)))
  let Y := (fun p : ℝ × E ↦ F p) ⁻¹' ball (0 : E) (d/2)
  have hYo : IsOpen Y := isOpen_ball.preimage hF.continuous
  have hYs : Icc (0 : ℝ) 1 ×ˢ ({0} : Set E) ⊆ Y := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    change x = 0 at hx
    subst x
    change F (t,0) ∈ ball (0 : E) (d/2)
    rw [hFz]
    exact mem_ball_self (by positivity)
  obtain ⟨B', C', _, hC', hTB', h0C', hBC'⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hYo hYs
  obtain ⟨η, hη, hηC⟩ := Metric.mem_nhds_iff.mp (hC'.mem_nhds (h0C' (mem_singleton 0)))
  refine ⟨H, hH, hK.of_isClosed_subset (isClosed_tsupport H) hHk, fun p hp ↦ (hKV (hHk hp)).2,
    min η r, lt_min hη hr, min_le_right _ _, ?_⟩
  intro t ht x hx u
  let p : ℝ × E := (t, x)
  have hp : p ∈ D := ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ball_subset_ball (min_le_right _ _) hx⟩
  have hpx : F p ∈ ball (0 : E) (d/2) :=
    hBC' ⟨hTB' ht, hηC (ball_subset_ball (min_le_left _ _) hx)⟩
  have hθp : t ∈ ball (1/2 : ℝ) (2/3) := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : H ∘ G =ᶠ[𝓝 p] P := by
    filter_upwards [hDc.mem_nhds hp,
      (isOpen_ball.preimage continuous_fst).mem_nhds (show p.1 ∈ _ from hθp),
      (isOpen_ball.preimage hF.continuous).mem_nhds hpx] with q hq htq hxq
    change θ q.1 * χ (F q) * P (k (G q)) = P q
    rw [θ.one_of_mem_closedBall (ball_subset_closedBall htq),
      χ.one_of_mem_closedBall (ball_subset_closedBall hxq), hkg hq, one_mul, one_mul]
  obtain ⟨e, hE⟩ := hMi p hp
  let v := e.symm u
  have hv : M p v = u := by rw [← hE]; exact e.apply_symm_apply u
  have hder := ((hH.differentiable (by simp) (G p)).hasFDerivAt.comp p
    (hG.differentiable (by simp) p).hasFDerivAt).fderiv
  have hh := DFunLike.congr_fun (he.fderiv_eq.symm.trans hder) (0, v)
  change fderiv ℝ P p (0, v) = fderiv ℝ H (G p) (fderiv ℝ G p (0, v)) at hh
  rw [hDG, ← hM, hv, hPv t x hp v, hv] at hh
  exact hh.symm

end

section

variable {n : ℕ} {H X : Type*} [TopologicalSpace H] [TopologicalSpace X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (StandardSpace n) H} [IsManifold I ∞ X]


private lemma chart_form_properties {form : TwoForm (X := X) I}
    (hform : IsSymplecticForm I form) (p : X) :
    let U := interior (extChartAt I p).target
    ContDiffOn ℝ ∞ (formInChart I form p) U ∧
      (∀ y ∈ U, extDeriv (formInChart I form p) y = 0) ∧
      ∀ y ∈ U, ∀ u, (∀ v, formInChart I form p y ![u, v] = 0) → u = 0 := by
  let e := extChartAt I p
  let U := interior e.target
  refine ⟨(hform.1 p).mono interior_subset, ?_, ?_⟩
  · intro y hy
    have hn : e.target ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have he := hform.2.1 p y (interior_subset hy)
    rwa [extDerivWithin, fderivWithin_of_mem_nhds hn] at he
  · intro y hy u hu
    change y ∈ U at hy
    have hy' : y ∈ e.target := interior_subset hy
    have hn : e.target ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have hm : range I ∈ 𝓝 y := Filter.mem_of_superset hn (extChartAt_target_subset_range p)
    let D := mfderivWithin 𝓘(ℝ, StandardSpace n) I e.symm e.target y
    have hD : D.IsInvertible := by
      change (mfderivWithin 𝓘(ℝ, StandardSpace n) I e.symm e.target y).IsInvertible
      rw [mfderivWithin_of_mem_nhds hn, ← mfderivWithin_of_mem_nhds hm]
      exact isInvertible_mfderivWithin_extChartAt_symm hy'
    obtain ⟨L, hL⟩ := hD
    let J := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
    have hzero : L (J u) = 0 := by
      apply hform.2.2 (e.symm y)
      intro w
      obtain ⟨v, rfl⟩ := (L.surjective.comp J.surjective) w
      specialize hu v
      change (form (e.symm y)).compContinuousLinearMap (D.comp J.toContinuousLinearMap) ![u, v] = 0 at hu
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at hu
      have hv : (⇑(D.comp J.toContinuousLinearMap) ∘ ![u, v]) = ![D (J u), D (J v)] := by
        funext i
        fin_cases i <;> rfl
      rw [hv] at hu
      change form (e.symm y) ![D (J u), D (J v)] = 0 at hu
      rwa [← hL] at hu
    exact (L.injective.comp J.injective) (by simpa using hzero)

private lemma standardForm_nondegenerate (u : (StandardSpace n))
    (h : ∀ v, standardForm u v = 0) : u = 0 := by
  apply PiLp.ext
  intro j
  cases j with
  | inl i =>
    have hi := h (PiLp.single 2 (Sum.inr i) 1)
    simpa [standardForm, PiLp.single_apply, mul_ite] using hi
  | inr i =>
    have hi := h (PiLp.single 2 (Sum.inl i) 1)
    simpa [standardForm, PiLp.single_apply, mul_ite] using hi

private lemma ballEmbedding_interior {form : TwoForm (X := X) I}
    {g : OpenBall n 1 → X} (hg : IsSymplecticBallEmbedding I form g) (x : OpenBall n 1) :
    I.IsInteriorPoint (g x) := by
  let D := mfderiv 𝓘(ℝ, StandardSpace n) I g x
  have hD : Injective D := by
    apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    change D u = 0 at hu
    apply standardForm_nondegenerate u
    intro v
    rw [← hg.2.2 x u v]
    change form (g x) ![D u, D v] = 0
    rw [hu]
    exact (form (g x)).toAlternatingMap.map_coord_zero (i := 0) rfl
  have hsurj : Surjective D := by
    let D' : (StandardSpace n) →ₗ[ℝ] (StandardSpace n) := D.toLinearMap
    exact (LinearMap.injective_iff_surjective (f := D')).mp hD
  exact MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
    (hg.2.1.mdifferentiableAt (by simp)) hsurj BoundarylessManifold.isInteriorPoint

private lemma symplecto_refl {form : TwoForm (X := X) I} :
    IsSymplectomorphism I form (Diffeomorph.refl I X ∞) := by
  intro x
  change (form x).compContinuousLinearMap (mfderiv I I id x) = form x
  rw [mfderiv_id]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

private lemma symplecto_trans {form : TwoForm (X := X) I}
    {a b : X ≃ₘ⟮I, I⟯ X} (ha : IsSymplectomorphism I form a)
    (hb : IsSymplectomorphism I form b) :
    IsSymplectomorphism I form (a.trans b) := by
  intro x
  rw [Diffeomorph.coe_trans, mfderiv_comp _ (b.mdifferentiable (by simp) _) (a.mdifferentiable (by simp) _)]
  apply ContinuousAlternatingMap.ext
  intro v
  change (form (b (a x))) (mfderiv I I b (a x) ∘ mfderiv I I a x ∘ v) = form x v
  exact (congrArg (fun T : TangentSpace I (a x) [⋀^Fin 2]→L[ℝ] ℝ ↦
    T (mfderiv I I a x ∘ v)) (hb (a x))).trans
    (congrArg (fun T : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ ↦ T v) (ha x))

private def IsAmbientPath (form : TwoForm (X := X) I)
    (Ψ : unitInterval → (X ≃ₘ⟮I, I⟯ X)) : Prop :=
  ContMDiff ((𝓡∂ 1).prod I) I ∞ (fun tx : unitInterval × X ↦ Ψ tx.1 tx.2) ∧
    (∀ t, IsSymplectomorphism I form (Ψ t)) ∧ ∀ x, Ψ 0 x = x

private lemma ambientPath_refl (form : TwoForm (X := X) I) :
    IsAmbientPath form (fun _ ↦ Diffeomorph.refl I X ∞) :=
  ⟨contMDiff_snd, fun _ ↦ symplecto_refl, fun _ ↦ rfl⟩

private lemma ambientPath_trans {form : TwoForm (X := X) I}
    {Φ Ψ : unitInterval → (X ≃ₘ⟮I, I⟯ X)}
    (hΦ : IsAmbientPath form Φ) (hΨ : IsAmbientPath form Ψ) :
    IsAmbientPath form (fun t ↦ (Φ t).trans (Ψ t)) :=
  ⟨hΨ.1.comp (contMDiff_fst.prodMk hΦ.1), fun t ↦ symplecto_trans (hΦ.2.1 t) (hΨ.2.1 t),
    fun x ↦ (congrArg (Ψ 0) (hΦ.2.2 x)).trans (hΨ.2.2 x)⟩

private lemma ballEmbedding_comp {form : TwoForm (X := X) I}
    {g : OpenBall n 1 → X} (hg : IsSymplecticBallEmbedding I form g)
    {a : X ≃ₘ⟮I, I⟯ X} (ha : IsSymplectomorphism I form a) :
    IsSymplecticBallEmbedding I form (a ∘ g) := by
  refine ⟨a.toHomeomorph.isEmbedding.comp hg.1, a.contMDiff.comp hg.2.1, ?_⟩
  intro x u v
  dsimp only
  rw [mfderiv_comp _ (a.mdifferentiable (by simp) _) (hg.2.1.mdifferentiableAt (by simp))]
  refine Eq.trans ?_ (hg.2.2 x u v)
  have he : mfderiv I I a (g x) ∘ ![mfderiv 𝓘(ℝ, StandardSpace n) I g x u, mfderiv 𝓘(ℝ, StandardSpace n) I g x v] =
      ![(mfderiv I I a (g x)).comp (mfderiv 𝓘(ℝ, StandardSpace n) I g x) u,
        (mfderiv I I a (g x)).comp (mfderiv 𝓘(ℝ, StandardSpace n) I g x) v] := by
    funext i
    fin_cases i <;> rfl
  have h := congrArg (fun T : TangentSpace I (g x) [⋀^Fin 2]→L[ℝ] ℝ ↦ T
      ![mfderiv 𝓘(ℝ, StandardSpace n) I g x u, mfderiv 𝓘(ℝ, StandardSpace n) I g x v]) (ha (g x))
  simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply, he, Function.comp_apply] using h

private lemma interior_patch (x : X) :
    ∃ U : Set X, U ∈ 𝓝 x ∧ IsPreconnected (U ∩ I.interior X) ∧
      U ⊆ closure (U ∩ I.interior X) := by
  let e := extChartAt I x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) x)
  let U := e.source ∩ e ⁻¹' Metric.ball (e x) r
  let C := Metric.ball (e x) r ∩ interior (range I)
  have hCt : C ⊆ e.target := fun y hy ↦ hball ⟨hy.1, interior_subset hy.2⟩
  have hchar (y : X) (hy : y ∈ e.source) :
      I.IsInteriorPoint y ↔ e y ∈ interior (range I) := by
    have hy' : y ∈ (chartAt H x).source := by
      change y ∈ (extChartAt I x).source at hy
      rwa [extChartAt_source] at hy
    have hA := I.isInteriorPoint_iff_of_mem_atlas (by simp : (∞ : ℕ∞ω) ≠ 0)
      (chart_mem_atlas H x) hy'
    refine hA.trans ⟨?_, ?_⟩
    · exact fun h ↦ interior_mono (extChartAt_target_subset_range x) h
    · exact fun h ↦ (chartAt H x).mem_interior_extend_target
        ((chartAt H x).map_source hy') h
  have heim : e.symm '' C = U ∩ I.interior X := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzs := e.map_target (hCt hz)
      exact ⟨⟨hzs, by simpa [e.right_inv (hCt hz)] using hz.1⟩,
        (hchar _ hzs).2 (by simpa [e.right_inv (hCt hz)] using hz.2)⟩
    · rintro ⟨⟨hys, hyb⟩, hyi⟩
      exact ⟨e y, ⟨hyb, (hchar _ hys).1 hyi⟩, e.left_inv hys⟩
  refine ⟨U, (isOpen_extChartAt_preimage' x Metric.isOpen_ball).mem_nhds
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, ?_, ?_⟩
  · rw [← heim]
    exact ((convex_ball (e x) r).inter I.convex_range.interior).isPreconnected.image _
      ((continuousOn_extChartAt_symm x).mono hCt)
  · rw [← heim]
    intro y hy
    have hycl : e y ∈ closure C := by
      have hl := I.range_subset_closure_interior (extChartAt_target_subset_range x (e.map_source hy.1))
      rw [mem_closure_iff_nhds] at hl ⊢
      intro s hs
      obtain ⟨z, ⟨hzs, hzb⟩, hzi⟩ :=
        hl _ (inter_mem hs (Metric.isOpen_ball.mem_nhds hy.2))
      exact ⟨z, hzs, hzb, hzi⟩
    have him := (continuousAt_extChartAt_symm' hy.1).continuousWithinAt.mem_closure_image hycl
    change e.symm (e y) ∈ closure (e.symm '' C) at him
    rw [e.left_inv hy.1] at him
    exact him

private lemma preconnected_interior [ConnectedSpace X] :
    IsPreconnected (I.interior X) := by
  intro u v hu hv huv hnu hnv
  by_contra hd
  have huvdis : Disjoint u v := by
    rw [Set.disjoint_left]
    intro x hxu hxv
    obtain ⟨W, hW, _, hclW⟩ := interior_patch (I := I) x
    obtain ⟨w, ⟨hwu, hwv⟩, _, hwi⟩ := mem_closure_iff_nhds.mp
      (hclW (mem_of_mem_nhds hW)) _ ((hu.inter hv).mem_nhds ⟨hxu, hxv⟩)
    exact hd ⟨w, hwi, hwu, hwv⟩
  let A := closure (u ∩ I.interior X)
  have hopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨U, hU, hc, hcl⟩ := interior_patch (I := I) x
    obtain ⟨y, hyU, hyu, hyi⟩ := mem_closure_iff_nhds.mp hx U hU
    have hsub : U ∩ I.interior X ⊆ u :=
      hc.subset_left_of_subset_union hu hv huvdis (fun _ hz ↦ huv hz.2)
        ⟨y, ⟨hyU, hyi⟩, hyu⟩
    exact mem_of_superset hU (hcl.trans (closure_mono fun _ h ↦ ⟨hsub h, h.2⟩))
  have hall : A = univ :=
    IsClopen.eq_univ ⟨isClosed_closure, hopen⟩ (by
      obtain ⟨x, hxi, hxu⟩ := hnu
      exact ⟨x, subset_closure ⟨hxu, hxi⟩⟩)
  obtain ⟨y, _, hyv⟩ := hnv
  have hyA : y ∈ A := by rw [hall]; trivial
  obtain ⟨z, hzv, hzu, hzi⟩ := mem_closure_iff_nhds.mp hyA v (hv.mem_nhds hyv)
  exact Set.disjoint_left.mp huvdis hzu hzv

private def Reach (form : TwoForm (X := X) I) (p q : X) : Prop :=
  ∃ Φ : unitInterval → (X ≃ₘ⟮I, I⟯ X), IsAmbientPath form Φ ∧ Φ 1 p = q

private lemma reach_refl (form : TwoForm (X := X) I) (p : X) : Reach form p p :=
  ⟨_, ambientPath_refl form, rfl⟩

private lemma reach_trans {form : TwoForm (X := X) I} {p q r : X}
    (hpq : Reach form p q) (hqr : Reach form q r) : Reach form p r := by
  obtain ⟨Φ, hΦ, hΦp⟩ := hpq
  obtain ⟨Ψ, hΨ, hΨq⟩ := hqr
  exact ⟨_, ambientPath_trans hΦ hΨ, (congrArg (Ψ 1) hΦp).trans hΨq⟩

private lemma reach_of_local [ConnectedSpace X] {form : TwoForm (X := X) I}
    (hloc : ∀ p, I.IsInteriorPoint p → ∀ᶠ q in 𝓝 p, Reach form p q ∧ Reach form q p)
    {p q : X} (hp : I.IsInteriorPoint p) (hq : I.IsInteriorPoint q) :
    Reach form p q := by
  let U : Set X := {x | x ∈ I.interior X ∧ Reach form p x ∧ Reach form x p}
  let V := I.interior X \ U
  have hU : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [(I.isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds hx.1,
      hloc x hx.1] with y hy hxy
    exact ⟨hy, reach_trans hx.2.1 hxy.1, reach_trans hxy.2 hx.2.2⟩
  have hV : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    filter_upwards [(I.isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).mem_nhds hx.1,
      hloc x hx.1] with y hy hxy
    exact ⟨hy, fun hyU ↦ hx.2 ⟨hx.1, reach_trans hyU.2.1 hxy.2,
      reach_trans hxy.1 hyU.2.2⟩⟩
  have hsub := (preconnected_interior (I := I)).subset_left_of_subset_union hU hV
    (disjoint_sdiff_right : Disjoint U V) (by
      intro x hx
      by_cases h : x ∈ U
      · exact Or.inl h
      · exact Or.inr ⟨hx, h⟩) ⟨p, hp, hp, reach_refl form p, reach_refl form p⟩
  exact (hsub hq).2.1

private def ballZero {r : ℝ} (hr : 0 < r) : OpenBall n r :=
  ⟨0, Metric.mem_ball_self hr⟩

private def ballIncl {r s : ℝ} (hrs : r ≤ s) (x : OpenBall n r) : OpenBall n s :=
  ⟨x, Metric.ball_subset_ball hrs x.property⟩

private lemma opens_val_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : TopologicalSpace.Opens E} (x : U) :
    ∀ u : E, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → E) x u = u := by
  let f : U → E := Subtype.val
  have he : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x f =ᶠ[𝓝 (x : E)] id := by
    have he := (U.chartAt_subtype_val_symm_eventuallyEq (H := E) (x := x)).symm
    change (fun y ↦ (↑((chartAt E x).symm y) : E)) =ᶠ[𝓝 (x : E)] id at he
    change (fun y ↦ (↑((chartAt E x).symm y) : E)) =ᶠ[𝓝 (x : E)] id
    exact he
  have hmd : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) f x
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x)) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    change HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) x f)
      (ContinuousLinearMap.id ℝ E) (range (𝓘(ℝ, E))) (x : E)
    rw [show range (𝓘(ℝ, E)) = univ from range_id, hasFDerivWithinAt_univ]
    exact (hasFDerivAt_id (x : E)).congr_of_eventuallyEq he
  intro u
  exact DFunLike.congr_fun hmd.mfderiv u

private lemma ball_map_extend [T2Space X] {r : ℝ} (a : OpenBall n r → X)
    (ha : ContMDiff 𝓘(ℝ, StandardSpace n) I ∞ a) (p : X) :
    let j := Subtype.val.extend a (fun _ ↦ p)
    ContMDiffOn 𝓘(ℝ, StandardSpace n) I ∞ j (ball 0 r) ∧
      (∀ x : OpenBall n r, j x = a x) ∧
      ∀ (x : OpenBall n r) (u : StandardSpace n),
        mfderiv 𝓘(ℝ, StandardSpace n) I j x u = mfderiv 𝓘(ℝ, StandardSpace n) I a x u := by
  let j := Subtype.val.extend a (fun _ ↦ p)
  have hja : (j ∘ Subtype.val : OpenBall n r → X) = a := extend_comp Subtype.val_injective _ _
  have hj (x : OpenBall n r) : ContMDiffAt 𝓘(ℝ, StandardSpace n) I ∞ j (x : StandardSpace n) :=
    contMDiffAt_subtype_iff.mp (by change ContMDiffAt _ _ _ (j ∘ Subtype.val) x; rw [hja]; exact ha x)
  refine ⟨fun x hx ↦ (hj ⟨x, hx⟩).contMDiffWithinAt, congrFun hja, ?_⟩
  intro x u
  have he := mfderiv_comp x ((hj x).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp) :
      MDifferentiableAt 𝓘(ℝ, StandardSpace n) 𝓘(ℝ, StandardSpace n) Subtype.val x)
  have he' := DFunLike.congr_fun he u
  change mfderiv 𝓘(ℝ, StandardSpace n) I (j ∘ Subtype.val) x u =
    mfderiv 𝓘(ℝ, StandardSpace n) I j x (mfderiv 𝓘(ℝ, StandardSpace n)
      𝓘(ℝ, StandardSpace n) (Subtype.val : OpenBall n r → StandardSpace n) x u) at he'
  rw [hja, opens_val_mfderiv] at he'
  exact he'.symm


private noncomputable def standardAlternatingForm : StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ i : Fin n, ContinuousAlternatingMap.alternatizeUncurryFin
    ((PiLp.proj (p := 2) (β := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inl i)).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (StandardSpace n) ℝ (0 : Fin 1)
        (PiLp.proj (p := 2) (β := fun _ : Fin n ⊕ Fin n ↦ ℝ) (Sum.inr i))))

private lemma standardAlternatingForm_apply (u v : StandardSpace n) :
    standardAlternatingForm ![u, v] = standardForm u v := by
  let w : Fin 2 → StandardSpace n := ![u, v]
  have hw0 : (0 : Fin 2).removeNth w = ![v] := by
    funext i; fin_cases i; rfl
  have hw1 : (1 : Fin 2).removeNth w = ![u] := by
    funext i; fin_cases i; rfl
  change standardAlternatingForm w = standardForm u v
  rw [standardAlternatingForm, ContinuousAlternatingMap.sum_apply, standardForm]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two, hw0, hw1]
  simp [w, mul_comm, sub_eq_add_neg]
private lemma ball_embedding_chart [T2Space X] {form : TwoForm (X := X) I}
    {a : OpenBall n 1 → X} (ha : IsSymplecticBallEmbedding I form a) :
    ∃ U : Set (StandardSpace n), ∃ S : Set X, ∃ j : StandardSpace n → X,
      ∃ k : X → StandardSpace n, IsOpen U ∧ IsOpen S ∧ (0 : StandardSpace n) ∈ U ∧
      U ⊆ ball 0 1 ∧ ContMDiffOn 𝓘(ℝ, StandardSpace n) I ∞ j U ∧
      ContMDiffOn I 𝓘(ℝ, StandardSpace n) ∞ k S ∧
      MapsTo j U S ∧ MapsTo k S U ∧ LeftInvOn j k S ∧ LeftInvOn k j U ∧
      (∀ x : OpenBall n 1, j x = a x) ∧
      ∀ y ∈ U, ∀ u v,
        let D := mfderiv 𝓘(ℝ, StandardSpace n) I j y
        form (j y) ![D u, D v] = standardForm u v := by
  let z : OpenBall n 1 := ballZero zero_lt_one
  let p := a z
  let j := Subtype.val.extend a (fun _ ↦ p)
  obtain ⟨hj, hja, hD⟩ := ball_map_extend a ha.2.1 p
  change ContMDiffOn _ _ _ j _ at hj
  change (∀ x : OpenBall n 1, j x = a x) at hja
  have hp0 : j 0 = p := hja z
  let e := extChartAt I p
  let V := interior e.target
  let T := e.source ∩ e ⁻¹' V
  have hT : IsOpen T := isOpen_extChartAt_preimage' p isOpen_interior
  have hp : p ∈ T :=
    ⟨mem_extChartAt_source p, I.isInteriorPoint_iff.mp (ballEmbedding_interior ha z)⟩
  have he : ContMDiffOn I 𝓘(ℝ, StandardSpace n) ∞ e T :=
    contMDiffOn_extChartAt.mono fun x hx ↦ by
      have hh := hx.1
      change x ∈ (extChartAt I p).source at hh
      rwa [extChartAt_source] at hh
  let W := ball (0 : StandardSpace n) 1 ∩ j ⁻¹' T
  have hW : IsOpen W :=
    hj.continuousOn.isOpen_inter_preimage isOpen_ball hT
  have hW0 : (0 : StandardSpace n) ∈ W :=
    ⟨mem_ball_self zero_lt_one, by simpa only [mem_preimage, hp0] using hp⟩
  have hg : ContDiffOn ℝ ∞ (e ∘ j) W :=
    (he.comp (hj.mono inter_subset_left) inter_subset_right).contDiffOn
  have hjσ (x : StandardSpace n) (hx : x ∈ ball 0 1) (u v : StandardSpace n) :
      form (j x) ![mfderiv 𝓘(ℝ, StandardSpace n) I j x u,
        mfderiv 𝓘(ℝ, StandardSpace n) I j x v] = standardForm u v := by
    let y : OpenBall n 1 := ⟨x, hx⟩
    have hu := hD y u
    have hv := hD y v
    change mfderiv 𝓘(ℝ, StandardSpace n) I j x u = mfderiv 𝓘(ℝ, StandardSpace n) I a y u at hu
    change mfderiv 𝓘(ℝ, StandardSpace n) I j x v = mfderiv 𝓘(ℝ, StandardSpace n) I a y v at hv
    have hy : j x = a y := hja y
    exact (show form (j x) ![mfderiv 𝓘(ℝ, StandardSpace n) I j x u,
      mfderiv 𝓘(ℝ, StandardSpace n) I j x v] = form (a y)
      ![mfderiv 𝓘(ℝ, StandardSpace n) I a y u, mfderiv 𝓘(ℝ, StandardSpace n) I a y v] by
        exact congrArg₂ (fun (p : X) (w : Fin 2 → StandardSpace n) ↦ form p w)
          hy (by rw [hu, hv] <;> rfl)).trans (ha.2.2 y u v)
  have hgi (x : StandardSpace n) (hx : x ∈ W) : (fderiv ℝ (e ∘ j) x).IsInvertible := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x
      ((he.contMDiffAt (hT.mem_nhds hx.2)).mdifferentiableAt (by simp))
      ((hj.contMDiffAt (isOpen_ball.mem_nhds hx.1)).mdifferentiableAt (by simp))]
    apply (isInvertible_mfderiv_extChartAt (I := I) (x := p) hx.2.1).comp
    let D := mfderiv 𝓘(ℝ, StandardSpace n) I j x
    have hi : Injective D := by
      apply (LinearMap.ker_eq_bot (f := D.toLinearMap)).mp
      rw [Submodule.eq_bot_iff]
      intro u hu
      change D u = 0 at hu
      apply standardForm_nondegenerate u
      intro v
      rw [← hjσ x hx.1 u v, show mfderiv 𝓘(ℝ, StandardSpace n) I j x u = 0 from hu]
      exact (form (j x)).toAlternatingMap.map_coord_zero (i := 0) rfl
    let D' : (StandardSpace n) →L[ℝ] (StandardSpace n) := D
    have hsur : Surjective D := (LinearMap.injective_iff_surjective (f := D'.toLinearMap)).mp hi
    exact ⟨(LinearEquiv.ofBijective D'.toLinearMap ⟨hi, hsur⟩).toContinuousLinearEquiv, rfl⟩
  obtain ⟨h, hg', hh0, hhW, hh⟩ := local_euclidean_inverse hW hg hW0 hgi
  let U := h.source
  let S := T ∩ e ⁻¹' h.target
  let k := h.symm ∘ e
  have hU : IsOpen U := h.open_source
  have hS : IsOpen S := by
    have heo := isOpen_extChartAt_preimage' (I := I) p h.open_target
    convert hT.inter heo using 1
    ext x
    exact ⟨fun hx ↦ ⟨hx.1, hx.1.1, hx.2⟩, fun hx ↦ ⟨hx.1, hx.2.2⟩⟩
  have hju : MapsTo j U T := fun x hx ↦ (hhW hx).2
  have hjs : MapsTo j U S := by
    intro x hx
    refine ⟨hju hx, ?_⟩
    change e (j x) ∈ h.target
    rw [← show h x = e (j x) from congrFun hg' x]
    exact h.map_source hx
  have hsk : MapsTo k S U := fun x hx ↦ h.map_target hx.2
  have hkj : LeftInvOn k j U := by
    intro x hx
    change h.symm (e (j x)) = x
    rw [← show h x = e (j x) from congrFun hg' x]
    exact h.left_inv hx
  have hjk : LeftInvOn j k S := by
    intro x hx
    have h1 : e (j (k x)) = e x := (congrFun hg' (k x)).symm.trans (h.right_inv hx.2)
    exact e.injOn (hju (hsk hx)).1 hx.1.1 h1
  refine ⟨U, S, j, k, hU, hS, hh0, fun x hx ↦ (hhW hx).1,
    hj.mono (fun x hx ↦ (hhW hx).1), ?_, hjs, hsk, hjk, hkj, hja,
    fun x hx ↦ hjσ x (hhW hx).1⟩
  exact hh.contMDiffOn.comp (he.mono inter_subset_left) inter_subset_right

private lemma symplectic_transition [T2Space X] {form : TwoForm (X := X) I}
    {b : OpenBall n 1 → X} (hb : IsSymplecticBallEmbedding I form b)
    {U : Set (StandardSpace n)} {S : Set X} (hU : IsOpen U) (hS : IsOpen S)
    {j : StandardSpace n → X} {k : X → StandardSpace n}
    (hj : ContMDiffOn 𝓘(ℝ, StandardSpace n) I ∞ j U)
    (hk : ContMDiffOn I 𝓘(ℝ, StandardSpace n) ∞ k S)
    (hkmap : MapsTo k S U) (hjk : LeftInvOn j k S) (h0 : (0 : StandardSpace n) ∈ U)
    (hj0 : j 0 = b (ballZero zero_lt_one)) (hk0 : k (j 0) = 0)
    (hσj : ∀ y ∈ U, ∀ u v,
      let D := mfderiv 𝓘(ℝ, StandardSpace n) I j y
      form (j y) ![D u, D v] = standardForm u v)
    (hjmap : MapsTo j U S) :
    ∃ V : Set (StandardSpace n), IsOpen V ∧ (0 : StandardSpace n) ∈ V ∧
      V ⊆ U ∧ V ⊆ ball 0 1 ∧
      ∃ g : StandardSpace n → StandardSpace n, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ InjOn g V ∧
        MapsTo g V U ∧
        (∀ (x : OpenBall n 1), (x : StandardSpace n) ∈ V → j (g x) = b x) ∧
        ∀ x ∈ V, ∀ u v, standardForm (fderiv ℝ g x u) (fderiv ℝ g x v) = standardForm u v := by
  let p := b (ballZero zero_lt_one)
  let j' := Subtype.val.extend b (fun _ ↦ p)
  obtain ⟨hb', hb'e, hb'D⟩ := ball_map_extend b hb.2.1 p
  change ContMDiffOn _ _ _ j' _ at hb'
  change (∀ x : OpenBall n 1, j' x = b x) at hb'e
  have hb0 : j' 0 = p := hb'e (ballZero zero_lt_one)
  let W := ball (0 : StandardSpace n) 1 ∩ j' ⁻¹' S
  have hW : IsOpen W := hb'.continuousOn.isOpen_inter_preimage isOpen_ball hS
  have hW0 : (0 : StandardSpace n) ∈ W := by
    refine ⟨mem_ball_self zero_lt_one, ?_⟩
    change j' 0 ∈ S
    rw [hb0, ← show j 0 = p from hj0]
    exact hjmap h0
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hW.mem_nhds hW0)
  let χ : ContDiffBump (0 : StandardSpace n) := ⟨r/2, r, by positivity, by linarith⟩
  let g (x : StandardSpace n) := χ x • k (j' x)
  let V := ball (0 : StandardSpace n) (r / 2) ∩ U
  have hV : IsOpen V := isOpen_ball.inter hU
  have hV0 : (0 : StandardSpace n) ∈ V := ⟨mem_ball_self (by positivity), h0⟩
  have hVW : V ⊆ W := fun x hx ↦ hrW (ball_subset_closedBall (ball_subset_ball (by linarith) hx.1))
  have hge (x : StandardSpace n) (hx : x ∈ V) : g x = k (j' x) := by
    have hχ : χ x = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hx.1)
    simp [g, hχ]
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · have hk' : ContDiffAt ℝ ∞ (k ∘ j') x :=
        ((hk.contMDiffAt (hS.mem_nhds hx.2)).comp x
          (hb'.contMDiffAt (isOpen_ball.mem_nhds hx.1))).contDiffAt
      exact χ.contDiff.contDiffAt.smul hk'
    · have hxe : x ∉ closedBall (0 : StandardSpace n) r := fun h ↦ hx (hrW h)
      have he : g =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hxe] with y hy
        have hχ : χ y = 0 := by
          by_contra! h
          exact hy (ball_subset_closedBall (χ.support_eq ▸ h))
        simp [g, hχ]
      exact contDiffAt_const.congr_of_eventuallyEq he
  have hpg : MapsTo g V U := fun x hx ↦ by rw [hge x hx]; exact hkmap (hVW hx).2
  have hjg (x : StandardSpace n) (hx : x ∈ V) : j (g x) = j' x := by
    rw [hge x hx]
    exact hjk (hVW hx).2
  refine ⟨V, hV, hV0, inter_subset_right, fun x hx ↦ (hVW hx).1, g, hg, ?_, ?_,
    hpg, fun x hx ↦ (hjg x hx).trans (hb'e x), ?_⟩
  · rw [hge 0 hV0, hb0, ← show j 0 = p from hj0, hk0]
  · intro x hx y hy he
    have hxy := (hjg x hx).symm.trans ((congrArg j he).trans (hjg y hy))
    have hsub : (⟨x, (hVW hx).1⟩ : OpenBall n 1) = ⟨y, (hVW hy).1⟩ :=
      hb.1.injective ((hb'e ⟨x, (hVW hx).1⟩).symm.trans (hxy.trans (hb'e ⟨y, (hVW hy).1⟩)))
    exact congrArg Subtype.val hsub
  · intro x hx u v
    have he : j ∘ g =ᶠ[𝓝 x] j' := by
      filter_upwards [hV.mem_nhds hx] with y hy using hjg y hy
    have hd := (he.mfderiv_eq (I := 𝓘(ℝ, StandardSpace n)) (I' := I))
    have hjd := (hj.contMDiffAt (hU.mem_nhds (hpg hx))).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt 𝓘(ℝ, StandardSpace n) 𝓘(ℝ, StandardSpace n) g x :=
      (hg.differentiable (by simp) x).mdifferentiableAt
    rw [mfderiv_comp x hjd hgd, mfderiv_eq_fderiv] at hd
    have hd' (w : StandardSpace n) :
        mfderiv 𝓘(ℝ, StandardSpace n) I j (g x) (fderiv ℝ g x w) =
          mfderiv 𝓘(ℝ, StandardSpace n) I j' x w :=
      DFunLike.congr_fun hd w
    let y : OpenBall n 1 := ⟨x, (hVW hx).1⟩
    refine (hσj (g x) (hpg hx) (fderiv ℝ g x u) (fderiv ℝ g x v)).symm.trans ?_
    change form (j (g x)) ![mfderiv 𝓘(ℝ, StandardSpace n) I j (g x) (fderiv ℝ g x u),
      mfderiv 𝓘(ℝ, StandardSpace n) I j (g x) (fderiv ℝ g x v)] = standardForm u v
    rw [hd', hd']
    have hval : j (g x) = b y := (hjg x hx).trans (hb'e y)
    exact (congrArg₂ (fun (p : X) (w : Fin 2 → StandardSpace n) ↦ form p w)
      hval (by rw [show mfderiv 𝓘(ℝ, StandardSpace n) I j' x u = _ from hb'D y u,
        show mfderiv 𝓘(ℝ, StandardSpace n) I j' x v = _ from hb'D y v] <;> rfl)).trans (hb.2.2 y u v)

private def IsBallPath (form : TwoForm (X := X) I) {r : ℝ}
    (f : ℝ → OpenBall n r → X) : Prop :=
  ∃ (U : Set (StandardSpace n)) (S : Set X) (j : StandardSpace n → X) (k : X → StandardSpace n)
    (F : ℝ × StandardSpace n → StandardSpace n),
    IsOpen U ∧ IsOpen S ∧ (0 : StandardSpace n) ∈ U ∧
    ContMDiffOn 𝓘(ℝ, StandardSpace n) I ∞ j U ∧ ContMDiffOn I 𝓘(ℝ, StandardSpace n) ∞ k S ∧
    MapsTo j U S ∧ MapsTo k S U ∧ LeftInvOn j k S ∧ LeftInvOn k j U ∧
    (∀ y ∈ U, ∀ u v, let D := mfderiv 𝓘(ℝ, StandardSpace n) I j y
       form (j y) ![D u, D v] = standardForm u v) ∧
    ContDiff ℝ ∞ F ∧ (∀ t, F (t, 0) = 0) ∧ (∀ x, F (0, x) = x) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 2, MapsTo (fun x ↦ F (t, x)) (ball 0 r) U ∧
       InjOn (fun x ↦ F (t, x)) (ball 0 r) ∧
       ∀ x ∈ ball 0 r, ∀ u v,
         let D := fderiv ℝ (fun y ↦ F (t, y)) x
         standardForm (D u) (D v) = standardForm u v) ∧
    ∀ t (x : OpenBall n r), f t x = j (F (t, x))

private lemma same_center_ball_path [T2Space X]
    {form : TwoForm (X := X) I} {a b : OpenBall n 1 → X}
    (ha : IsSymplecticBallEmbedding I form a) (hb : IsSymplecticBallEmbedding I form b)
    (hcenter : a (ballZero zero_lt_one) = b (ballZero zero_lt_one)) :
    ∃ (r : ℝ) (hr : 0 < r) (hrs : r ≤ 1), ∃ f : ℝ → OpenBall n r → X,
      IsBallPath form f ∧ f 0 = a ∘ ballIncl hrs ∧ f 1 = b ∘ ballIncl hrs := by
  obtain ⟨U, S, j, k, hU, hS, hU0, _, hj, hk, hjmap, hkmap, hjk, hkj, hja, hσ⟩ :=
    ball_embedding_chart ha
  have hj0 : j 0 = b (ballZero zero_lt_one) := (hja (ballZero zero_lt_one)).trans hcenter
  obtain ⟨V, hV, hV0, hVU, _, g, hg, hg0, hgi, _, hjg, hgσ⟩ :=
    symplectic_transition hb hU hS hj hk hkmap hjk hU0 hj0 (hkj hU0) hσ hjmap
  have hnd (u : StandardSpace n) : (∀ v, formFlat standardAlternatingForm u v = 0) → u = 0 := by
    simpa only [formFlat_apply, standardAlternatingForm_apply] using standardForm_nondegenerate u
  have hgσ' (x : StandardSpace n) (hx : x ∈ V) (u v : StandardSpace n) :
      formFlat standardAlternatingForm (fderiv ℝ g x u) (fderiv ℝ g x v) =
        formFlat standardAlternatingForm u v := by
    simpa only [formFlat_apply, standardAlternatingForm_apply] using hgσ x hx u v
  obtain ⟨R, hR, hRV, F, hF, hFz, hF0, hF1, hp⟩ :=
    symplectic_germ_path standardAlternatingForm hnd hg hg0 hV hV0 hgi hgσ'
  let r := min R 1
  have hr : 0 < r := lt_min hR zero_lt_one
  have hrs : r ≤ 1 := min_le_right _ _
  have hsub : ball (0 : StandardSpace n) r ⊆ ball 0 R := ball_subset_ball (min_le_left _ _)
  let f (t : ℝ) (x : OpenBall n r) := j (F (t, x))
  refine ⟨r, hr, hrs, f, ⟨U, S, j, k, F, hU, hS, hU0, hj, hk, hjmap, hkmap, hjk, hkj,
    hσ, hF, hFz, hF0, ?_, fun _ _ ↦ rfl⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨hm, hi, hs⟩ := hp t ht
    refine ⟨(hm.mono_left hsub).mono_right hVU, hi.mono hsub, fun x hx u v ↦ ?_⟩
    simpa only [formFlat_apply, standardAlternatingForm_apply] using hs x (hsub hx) u v
  · funext x
    change j (F (0, x)) = a (ballIncl hrs x)
    rw [hF0]
    exact hja (ballIncl hrs x)
  · funext x
    change j (F (1, x)) = b (ballIncl hrs x)
    rw [hF1]
    exact hjg (ballIncl hrs x) (hRV (hsub x.property))

private lemma glue_chart_flow [T2Space X] {form : TwoForm (X := X) I}
    {U : Set (StandardSpace n)} {S : Set X} (hU : IsOpen U) (hS : IsOpen S)
    {j : StandardSpace n → X} {k : X → StandardSpace n}
    (hj : ContMDiffOn 𝓘(ℝ, StandardSpace n) I ∞ j U)
    (hk : ContMDiffOn I 𝓘(ℝ, StandardSpace n) ∞ k S)
    (hjmap : MapsTo j U S) (hkmap : MapsTo k S U)
    (hjk : LeftInvOn j k S) (hkj : LeftInvOn k j U)
    {σ : StandardSpace n → StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ y ∈ U, ∀ u v,
      let D := mfderiv 𝓘(ℝ, StandardSpace n) I j y
      form (j y) ![D u, D v] = σ y ![u, v])
    {K : Set (StandardSpace n)} (hK : IsCompact K) (hKU : K ⊆ U)
    {F J : ℝ × StandardSpace n → StandardSpace n}
    (hF : ContDiff ℝ ∞ F) (hJ : ContDiff ℝ ∞ J) (h0 : ∀ x, F (0, x) = x)
    (hJF : ∀ t, LeftInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x)))
    (hFJ : ∀ t, RightInverse (fun y ↦ J (t, y)) (fun x ↦ F (t, x)))
    (hfix : ∀ t x, x ∉ K → F (t, x) = x)
    (hpres : ∀ t x, x ∈ U → ∀ u v,
      let D := fderiv ℝ (fun y ↦ F (t, y)) x
      σ (F (t, x)) ![D u, D v] = σ x ![u, v]) :
    ∃ Ψ : ℝ → (X ≃ₘ⟮I, I⟯ X),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun tx : ℝ × X ↦ Ψ tx.1 tx.2) ∧
      (∀ t, IsSymplectomorphism I form (Ψ t)) ∧ (∀ x, Ψ 0 x = x) ∧
      ∀ t y, y ∈ U → Ψ t (j y) = j (F (t, y)) := by
  classical
  let P (G : ℝ × StandardSpace n → StandardSpace n) (t : ℝ) (x : X) :=
    if x ∈ S then j (G (t, k x)) else x
  have hPeq (G : ℝ × StandardSpace n → StandardSpace n) (t : ℝ) {x : X} (hx : x ∈ S) :
      P G t x = j (G (t, k x)) := if_pos hx
  have hPout (G : ℝ × StandardSpace n → StandardSpace n) (t : ℝ) {x : X} (hx : x ∉ S) :
      P G t x = x := if_neg hx
  have hJF' (t : ℝ) (y : StandardSpace n) : J (t, F (t, y)) = y := hJF t y
  have hFJ' (t : ℝ) (y : StandardSpace n) : F (t, J (t, y)) = y := hFJ t y
  have hfixJ (t : ℝ) (y : StandardSpace n) (hy : y ∉ K) : J (t, y) = y := by
    simpa only [hfix t y hy] using hJF' t y
  have hFmap (t : ℝ) : MapsTo (fun y ↦ F (t, y)) U U := by
    intro y hy
    by_contra hg
    exact hg (show F (t, y) ∈ U from by
      rwa [← hfixJ t (F (t, y)) (fun h ↦ hg (hKU h)), hJF' t y])
  have hJmap (t : ℝ) : MapsTo (fun y ↦ J (t, y)) U U := by
    intro y hy
    by_contra hg
    exact hg (show J (t, y) ∈ U from by
      rwa [← hfix t (J (t, y)) (fun h ↦ hg (hKU h)), hFJ' t y])
  have hPs (G : ℝ × StandardSpace n → StandardSpace n)
      (hGmap : ∀ t, MapsTo (fun y ↦ G (t, y)) U U) (t : ℝ) {x : X} (hx : x ∈ S) :
      P G t x ∈ S := by
    rw [hPeq _ _ hx]
    exact hjmap (hGmap t (hkmap hx))
  have hclosed : IsClosed (j '' K) := (hK.image_of_continuousOn
    (hj.continuousOn.mono hKU)).isClosed
  have hlocal (G : ℝ × StandardSpace n → StandardSpace n)
      (hGfix : ∀ t y, y ∉ K → G (t, y) = y) (t : ℝ) {x : X} (hx : x ∉ j '' K) :
      P G t x = x := by
    by_cases hs : x ∈ S
    · have hx' : k x ∉ K := fun h ↦ hx ⟨k x, h, hjk hs⟩
      rw [hPeq _ _ hs, hGfix t (k x) hx', hjk hs]
    · exact if_neg hs
  have hsmooth (G : ℝ × StandardSpace n → StandardSpace n)
      (hG : ContDiff ℝ ∞ G) (hGmap : ∀ t, MapsTo (fun y ↦ G (t, y)) U U)
      (hGfix : ∀ t y, y ∉ K → G (t, y) = y) :
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun tx : ℝ × X ↦ P G tx.1 tx.2) := by
    intro tx
    by_cases hx : tx.2 ∈ S
    · have hka := (hk.contMDiffAt (hS.mem_nhds hx)).comp tx
        (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := I))
      have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × StandardSpace n) ∞
          (fun z : ℝ × X ↦ (z.1, k z.2)) tx :=
        (contMDiffAt_prod_module_iff _).mpr ⟨contMDiffAt_fst, hka⟩
      have hGa := hG.contMDiff.contMDiffAt.comp tx hpair
      have hja := (hj.contMDiffAt (hU.mem_nhds (hGmap tx.1 (hkmap hx)))).comp tx hGa
      apply hja.congr_of_eventuallyEq
      filter_upwards [(hS.preimage continuous_snd).mem_nhds (show tx ∈ Prod.snd ⁻¹' S from hx)]
        with ty hy
      exact if_pos hy
    · have hnot : tx.2 ∉ j '' K := by
        rintro ⟨y, hy, he⟩
        exact hx (he ▸ hjmap (hKU hy))
      apply contMDiffAt_snd.congr_of_eventuallyEq
      filter_upwards [(hclosed.isOpen_compl.preimage continuous_snd).mem_nhds
        (show tx ∈ Prod.snd ⁻¹' (j '' K)ᶜ from hnot)] with ty hy
      exact hlocal G hGfix ty.1 hy
  have hP := hsmooth F hF hFmap hfix
  have hQ := hsmooth J hJ hJmap hfixJ
  let Ψ (t : ℝ) : X ≃ₘ⟮I, I⟯ X :=
    ⟨⟨P F t, P J t,
      fun x ↦ by
        by_cases hx : x ∈ S
        · change P J t (P F t x) = x
          rw [hPeq _ _ (hPs F hFmap t hx), hPeq _ _ hx, hkj (hFmap t (hkmap hx)),
            hJF' t (k x), hjk hx]
        · change P J t (P F t x) = x
          rw [hPout _ _ hx, hPout _ _ hx],
      fun x ↦ by
        by_cases hx : x ∈ S
        · change P F t (P J t x) = x
          rw [hPeq _ _ (hPs J hJmap t hx), hPeq _ _ hx, hkj (hJmap t (hkmap hx)),
            hFJ' t (k x), hjk hx]
        · change P F t (P J t x) = x
          rw [hPout _ _ hx, hPout _ _ hx]⟩,
      hP.comp (contMDiff_const.prodMk contMDiff_id),
      hQ.comp (contMDiff_const.prodMk contMDiff_id)⟩
  refine ⟨Ψ, hP, ?_, ?_, ?_⟩
  · intro t x
    by_cases hx : x ∈ S
    · let y := k x
      let z := F (t, y)
      let A := mfderiv 𝓘(ℝ, StandardSpace n) I j y
      let B := mfderiv I 𝓘(ℝ, StandardSpace n) k x
      let C := fderiv ℝ (fun q ↦ F (t, q)) y
      let D := mfderiv 𝓘(ℝ, StandardSpace n) I j z
      have hy : y ∈ U := hkmap hx
      have hz : z ∈ U := hFmap t hy
      have hjy : j y = x := hjk hx
      have hka := (hk.contMDiffAt (hS.mem_nhds hx)).mdifferentiableAt (by simp)
      have hja := (hj.contMDiffAt (hU.mem_nhds hz)).mdifferentiableAt (by simp)
      have hFt : ContMDiff 𝓘(ℝ, StandardSpace n) 𝓘(ℝ, StandardSpace n) ∞
          (fun q ↦ F (t, q)) := (hF.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      have hFa := hFt.mdifferentiableAt (by simp) (x := y)
      have hdf : mfderiv I I (Ψ t) x = D.comp (C.comp B) := by
        have he : ⇑(Ψ t) =ᶠ[𝓝 x] (j ∘ (fun q ↦ F (t, q)) ∘ k) := by
          filter_upwards [hS.mem_nhds hx] with q hq
          exact if_pos hq
        rw [he.mfderiv_eq, mfderiv_comp x hja (hFa.comp x hka),
          mfderiv_comp x hFa hka, mfderiv_eq_fderiv]
        rfl
      have hAB (u : TangentSpace I x) : A (B u) = u := by
        have he : j ∘ k =ᶠ[𝓝 x] id := by
          filter_upwards [hS.mem_nhds hx] with q hq
          exact hjk hq
        have hja' := (hj.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
        have hh := he.mfderiv_eq (I := I) (I' := I)
        rw [mfderiv_comp x hja' hka, mfderiv_id] at hh
        exact congrArg (fun L : TangentSpace I x →L[ℝ] TangentSpace I x ↦ L u) hh
      have heval : Ψ t x = j z := if_pos hx
      apply ContinuousAlternatingMap.ext
      intro v
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv]
      change (form (Ψ t x)).compContinuousLinearMap (mfderiv I I (Ψ t) x) ![v 0, v 1] = _
      refine (form_comp_pair (form (Ψ t x)) (mfderiv I I (Ψ t) x) (v 0) (v 1)).trans ?_
      rw [hdf, heval]
      change form (j z) ![D (C (B (v 0))), D (C (B (v 1)))] = form x ![v 0, v 1]
      calc
        _ = σ z ![C (B (v 0)), C (B (v 1))] := hσ z hz _ _
        _ = σ y ![B (v 0), B (v 1)] := hpres t y hy _ _
        _ = form (j y) ![A (B (v 0)), A (B (v 1))] := (hσ y hy _ _).symm
        _ = _ := by rw [hAB, hAB, hjy]
    · have hnot : x ∉ j '' K := by
        rintro ⟨y, hy, rfl⟩
        exact hx (hjmap (hKU hy))
      have he : ⇑(Ψ t) =ᶠ[𝓝 x] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with y hy
        exact hlocal F hfix t hy
      rw [he.eq_of_nhds, he.mfderiv_eq, mfderiv_id]
      apply ContinuousAlternatingMap.ext
      intro v
      rfl
  · intro x
    change P F 0 x = x
    by_cases hx : x ∈ S
    · rw [hPeq _ _ hx, h0, hjk hx]
    · exact if_neg hx
  · intro t y hy
    change P F t (j y) = _
    rw [hPeq _ _ (hjmap hy), hkj hy]

private lemma ambientPath_of_real {form : TwoForm (X := X) I}
    {Ψ : ℝ → (X ≃ₘ⟮I, I⟯ X)}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun tx : ℝ × X ↦ Ψ tx.1 tx.2))
    (hs : ∀ t, IsSymplectomorphism I form (Ψ t)) (h0 : ∀ x, Ψ 0 x = x) :
    IsAmbientPath form (fun t : unitInterval ↦ Ψ t) := by
  have ht : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : unitInterval → ℝ) :=
    contMDiff_subtypeVal_Icc
  exact ⟨hΨ.comp ((ht.comp contMDiff_fst).prodMk contMDiff_snd), fun t ↦ hs t, h0⟩
private lemma linear_hamiltonian_cutoff {U : Set (StandardSpace n)} (hU : IsOpen U)
    {σ : StandardSpace n → StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ} (hσ : ContDiffOn ℝ ∞ σ U)
    {c : StandardSpace n} {r : ℝ} (hr : 0 < r) (hrU : closedBall c r ⊆ U)
    {x y : StandardSpace n} (hx : x ∈ ball c (r / 20)) (hy : y ∈ ball c (r / 20)) :
    let γ := fun t : ℝ ↦ x + t • (y - x)
    ∃ H : ℝ × StandardSpace n → ℝ,
      ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H ⊆ Prod.snd ⁻¹' U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U ∧
        ∀ u, fderiv ℝ H (t, γ t) (0, u) = σ (γ t) ![y - x, u] := by
  let γ := fun t : ℝ ↦ x + t • (y - x)
  let θ : ContDiffBump (0 : ℝ) := ⟨3/2, 2, by norm_num, by norm_num⟩
  let χ : ContDiffBump c := ⟨r/2, r, by positivity, by linarith⟩
  let H (tx : ℝ × StandardSpace n) :=
    θ tx.1 * χ tx.2 * formFlat (σ (γ tx.1)) (y - x) (tx.2 - γ tx.1)
  have hγ : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hγb {t : ℝ} (ht : |t| < 3) : γ t ∈ ball c (r / 2) := by
    rw [mem_ball_iff_norm] at hx hy ⊢
    have hd : ‖y - x‖ < r / 10 := by
      calc
        ‖y - x‖ = ‖(y - c) + -(x - c)‖ := by rw [← sub_eq_add_neg, sub_sub_sub_cancel_right]
        _ ≤ ‖y - c‖ + ‖x - c‖ := by simpa only [norm_neg] using norm_add_le (y - c) (-(x - c))
        _ < r / 10 := by linarith
    have ht' : |t| * ‖y - x‖ ≤ 3 * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
    change ‖x + t • (y - x) - c‖ < _
    rw [add_sub_right_comm]
    have he := norm_add_le (x - c) (t • (y - x))
    rw [norm_smul, Real.norm_eq_abs] at he
    linarith
  have hγU {t : ℝ} (ht : |t| < 3) : γ t ∈ U :=
    hrU (ball_subset_closedBall (ball_subset_ball (by linarith : r / 2 ≤ r) (hγb ht)))
  let K := closedBall (0 : ℝ) 2 ×ˢ closedBall c r
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hs : tsupport H ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro tx htx
    have ht : θ tx.1 ≠ 0 := fun h ↦ htx (by simp [H, h])
    have hx : χ tx.2 ≠ 0 := fun h ↦ htx (by simp [H, h])
    have ht' : tx.1 ∈ support θ := ht
    have hx' : tx.2 ∈ support χ := hx
    rw [θ.support_eq] at ht'
    rw [χ.support_eq] at hx'
    exact ⟨ball_subset_closedBall ht', ball_subset_closedBall hx'⟩
  have hH : ContDiff ℝ ∞ H := by
    rw [contDiff_iff_contDiffAt]
    intro tx
    by_cases ht : |tx.1| < 3
    · have hg := hγ.contDiffAt.comp tx contDiff_fst.contDiffAt
      have hσa := ((hU.contDiffOn_iff.mp hσ) (hγU ht)).comp tx hg
      let L : (StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
          StandardSpace n →L[ℝ] StandardSpace n →L[ℝ] ℝ := formFlat
      have hLc : ContDiff ℝ ∞ (fun A : StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ ↦ L A) :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
          (E := StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ)
          (F := StandardSpace n →L[ℝ] StandardSpace n →L[ℝ] ℝ) L
      have hL := hLc.contDiffAt.comp tx hσa
      exact ((θ.contDiff.contDiffAt.comp tx contDiff_fst.contDiffAt).mul
        (χ.contDiff.contDiffAt.comp tx contDiff_snd.contDiffAt)).mul
          ((hL.clm_apply contDiffAt_const).clm_apply (contDiff_snd.contDiffAt.sub hg))
    · have hnot : tx ∉ K := fun h ↦ ht (lt_of_le_of_lt
        (by simpa [Real.dist_eq] using h.1 : |tx.1| ≤ 2) (by norm_num))
      exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hnot (hs h))
  refine ⟨H, hH, hK.of_isClosed_subset (isClosed_tsupport H) hs,
    fun tx h ↦ hrU (hs h).2, ?_⟩
  intro t ht
  have ht3 : |t| < 3 := by rw [abs_of_nonneg ht.1]; linarith [ht.2]
  have htθ : θ t = 1 := θ.one_of_mem_closedBall (by
    change dist t 0 ≤ (3/2 : ℝ)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2])
  have hχ := χ.eventuallyEq_one_of_mem_ball (hγb ht3)
  refine ⟨hγU ht3, ?_⟩
  intro u
  let L := formFlat (σ (γ t)) (y - x)
  have he : (fun z ↦ H (t, z)) =ᶠ[𝓝 (γ t)] (fun z ↦ L (z - γ t)) := by
    filter_upwards [hχ] with z hz
    change χ z = 1 at hz
    simp [H, htθ, hz, L]
  have hL : HasFDerivAt (fun z ↦ L (z - γ t)) L (γ t) := by
    simp only [map_sub]
    exact L.hasFDerivAt.sub_const (L (γ t))
  have he' : HasFDerivAt (fun z ↦ H (t, z)) L (γ t) := he.hasFDerivAt_iff.mpr hL
  let R := ContinuousLinearMap.inr ℝ ℝ (StandardSpace n)
  have hR : HasFDerivAt (fun z : StandardSpace n ↦ (t, z)) R (γ t) :=
    (hasFDerivAt_const t _).prodMk (hasFDerivAt_id _)
  have hHd := ((hH.differentiable (by simp) (t, γ t)).hasFDerivAt.comp (γ t) hR)
  have hh : (fderiv ℝ H (t, γ t)).comp R = L := hHd.unique he'
  exact (congrArg (fun T : StandardSpace n →L[ℝ] ℝ ↦ T u) hh).trans (formFlat_apply _ _ _)

private lemma local_hamiltonian_motion [T2Space X] {form : TwoForm (X := X) I}
    (hform : IsSymplecticForm I form) (p : X) (hp : I.IsInteriorPoint p) :
    ∀ᶠ q in 𝓝 p, Reach form p q ∧ Reach form q p := by
  let e := extChartAt I p
  let U := interior e.target
  let S := e.source ∩ e ⁻¹' U
  let c := e p
  have hU : IsOpen U := isOpen_interior
  have hS : IsOpen S := isOpen_extChartAt_preimage' p hU
  have hc : c ∈ U := I.isInteriorPoint_iff.mp hp
  have hpS : p ∈ S := ⟨mem_extChartAt_source p, hc⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hc)
  let σ := formInChart I form p
  obtain ⟨hσ, hclosed, hnd⟩ := chart_form_properties hform p
  have move (x y : StandardSpace n) (hx : x ∈ ball c (r / 20)) (hy : y ∈ ball c (r / 20)) :
      Reach form (e.symm x) (e.symm y) := by
    obtain ⟨H, hH, hHc, hHs, hHd⟩ := linear_hamiltonian_cutoff hU hσ hr hrU hx hy
    obtain ⟨V, F, J, hV, hF, hJ, h0, hJF, hFJ, hfix, _, hpres, huniq⟩ :=
      compact_hamiltonian_flow hU hσ hclosed hnd hH hHc hHs
    have hj : ContMDiffOn 𝓘(ℝ, StandardSpace n) I ∞ e.symm U :=
      (contMDiffOn_extChartAt_symm p).mono interior_subset
    have hk : ContMDiffOn I 𝓘(ℝ, StandardSpace n) ∞ e S :=
      contMDiffOn_extChartAt.mono (fun _ hy ↦ by
        have ht := hy.1
        change _ ∈ (extChartAt I p).source at ht
        rwa [extChartAt_source] at ht)
    have hjmap : MapsTo e.symm U S := by
      intro y hy
      refine ⟨e.map_target (interior_subset hy), ?_⟩
      change e (e.symm y) ∈ U
      rwa [e.right_inv (interior_subset hy)]
    have hpull (y : StandardSpace n) (hy : y ∈ U) (u v : StandardSpace n) :
        let D := mfderiv 𝓘(ℝ, StandardSpace n) I e.symm y
        form (e.symm y) ![D u, D v] = σ y ![u, v] := by
      dsimp only [σ, formInChart]
      have hny : e.target ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
      rw [mfderivWithin_of_mem_nhds hny]
      exact (form_comp_pair (form (e.symm y))
        ((mfderiv 𝓘(ℝ, StandardSpace n) I e.symm y).comp
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm.toContinuousLinearMap) u v).symm
    obtain ⟨Ψ, hΨ, hsym, hstart, hlocal⟩ :=
      glue_chart_flow hU hS hj hk hjmap (fun _ h ↦ h.2)
        (fun _ h ↦ e.left_inv h.1) (fun _ h ↦ e.right_inv (interior_subset h))
        hpull (hHc.image continuous_snd) (image_subset_iff.mpr hHs) hF hJ h0 hJF hFJ hfix hpres
    refine ⟨fun t ↦ Ψ t, ambientPath_of_real hΨ hsym hstart, ?_⟩
    let γ := fun t : ℝ ↦ x + t • (y - x)
    have hγd (t : ℝ) : HasDerivAt γ (y - x) t := by
      simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ1 : γ 1 = y := by simp [γ, add_sub_cancel]
    have hs (t : ℝ) (ht : t ∈ Ico 0 1) : HasDerivWithinAt γ (V (t, γ t)) (Ici t) t := by
      obtain ⟨htU, hde⟩ := hHd t ⟨ht.1, ht.2.le⟩
      change γ t ∈ U at htU
      have he : V (t, γ t) = y - x := by
        apply (formFlat_invertible (σ (γ t)) (hnd _ htU)).injective
        apply ContinuousLinearMap.ext
        intro u
        rw [formFlat_apply, formFlat_apply, hV t (γ t) htU, hde]
      rw [he]
      exact (hγd t).hasDerivWithinAt
    have hcont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have he := huniq 1 zero_le_one γ hcont.continuousOn hs
    rw [hγ1, hγ0] at he
    have hxU : x ∈ U := hrU (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
    exact (hlocal 1 x hxU).trans (congrArg e.symm he.symm)
  have hN : e.source ∩ e ⁻¹' ball c (r / 20) ∈ 𝓝 p :=
    (isOpen_extChartAt_preimage' p isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source p, mem_ball_self (by positivity)⟩
  filter_upwards [hN] with q hq
  have hpc : e.symm c = p := e.left_inv hpS.1
  have hqc : e.symm (e q) = q := e.left_inv hq.1
  have hcb : c ∈ ball c (r / 20) := mem_ball_self (by positivity)
  exact ⟨by simpa only [hpc, hqc] using move c (e q) hcb hq.2,
         by simpa only [hpc, hqc] using move (e q) c hq.2 hcb⟩

private lemma extend_ball_path [T2Space X]
    {form : TwoForm (X := X) I}
    {r : ℝ} (hr : 0 < r) {f : ℝ → OpenBall n r → X}
    (hf : IsBallPath form f) :
    ∃ η > (0 : ℝ), ∃ Ψ : unitInterval → (X ≃ₘ⟮I, I⟯ X),
      IsAmbientPath form Ψ ∧ ∀ x : OpenBall n r,
        (x : StandardSpace n) ∈ Metric.ball 0 η → Ψ 1 (f 0 x) = f 1 x := by
  obtain ⟨U, S, j, k, P, hU, hS, hU0, hj, hk, hjmap, hkmap, hjk, hkj, hσ, hP,
    hPz, hP0, hp, hf⟩ := hf
  let σ : StandardSpace n [⋀^Fin 2]→L[ℝ] ℝ := standardAlternatingForm
  have hnd (u : StandardSpace n) : (∀ v, formFlat σ u v = 0) → u = 0 := by
    simpa only [σ, formFlat_apply, standardAlternatingForm_apply] using standardForm_nondegenerate u
  have hp' (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      MapsTo (fun x ↦ P (t, x)) (ball 0 r) U ∧ InjOn (fun x ↦ P (t, x)) (ball 0 r) ∧
        ∀ x ∈ ball 0 r, ∀ u v,
        let D := fderiv ℝ (fun y ↦ P (t, y)) x
        formFlat σ (D u) (D v) = formFlat σ u v := by
    simpa only [σ, formFlat_apply, standardAlternatingForm_apply] using hp t ht
  obtain ⟨H, hH, hc, hs, η, hη, hηr, hHd⟩ :=
    coordinate_path_hamiltonian σ hnd hU hU0 hr hP hPz hp'
  obtain ⟨V, F, J, hV, hF, hJ, hF0, hJF, hFJ, hfix, _, hpres, huniq⟩ :=
    compact_hamiltonian_flow hU (σ := fun _ ↦ σ) contDiffOn_const
      (fun x _ ↦ constant_two_form_closed σ x)
      (fun x _ u hu ↦ hnd u (fun v ↦ (formFlat_apply σ u v).trans (hu v))) hH hc hs
  have hK : IsCompact (Prod.snd '' tsupport H) := hc.isCompact.image continuous_snd
  have hKU : Prod.snd '' tsupport H ⊆ U := image_subset_iff.mpr hs
  have hσ' : ∀ y ∈ U, ∀ u v, let D := mfderiv 𝓘(ℝ, StandardSpace n) I j y
      form (j y) ![D u, D v] = σ ![u, v] := by
    intro y hy u v
    exact (hσ y hy u v).trans (standardAlternatingForm_apply u v).symm
  obtain ⟨Ψ, hΨ, hΨs, hΨ0, hlocal⟩ :=
    glue_chart_flow hU hS hj hk hjmap hkmap hjk hkj hσ' hK hKU hF hJ hF0 hJF hFJ hfix hpres
  refine ⟨η, hη, fun t ↦ Ψ t, ambientPath_of_real hΨ hΨs hΨ0, ?_⟩
  intro x hx
  let γ (t : ℝ) := P (t, (x : StandardSpace n))
  have hγ : ContDiff ℝ ∞ γ := hP.comp (contDiff_id.prodMk contDiff_const)
  have hγU (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ U :=
    (hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 x.property
  have hγ0 : γ 0 = x := hP0 x
  have hd (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      HasDerivWithinAt γ (V (t, γ t)) (Ici t) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have harg : HasDerivAt (fun r : ℝ ↦ (r, (x : StandardSpace n))) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
    have he : fderiv ℝ P (t, x) (1, 0) = V (t, γ t) := by
      apply sub_eq_zero.mp
      apply hnd
      intro u
      rw [map_sub, sub_apply, sub_eq_zero, formFlat_apply σ (V (t, γ t)) u, hV t _ (hγU t ht') u]
      exact (hHd t ht' x hx u).symm
    have h := (hP.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t harg
    rw [he] at h
    exact h.hasDerivWithinAt
  have he := huniq 1 zero_le_one γ hγ.continuous.continuousOn hd
  have hxU : (x : StandardSpace n) ∈ U := hγ0 ▸ hγU 0 (by simp)
  change Ψ 1 (f 0 x) = f 1 x
  rw [hf 0 x, hf 1 x, hP0, hlocal 1 x hxU]
  change j (F (1, x)) = j (γ 1)
  rw [he, hγ0]

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_176743.main := by
  intro n H X _ _ _ I _ _ _ _ _ form hform g₁ g₂ hg₁ hg₂
  let z : OpenBall n 1 := ballZero zero_lt_one
  obtain ⟨Φ, hΦ, hΦz⟩ := reach_of_local (local_hamiltonian_motion hform)
    (ballEmbedding_interior hg₁ z) (ballEmbedding_interior hg₂ z)
  obtain ⟨r, hr, hrs, f, hf, hfst, hlst⟩ :=
    same_center_ball_path (ballEmbedding_comp hg₁ (hΦ.2.1 1)) hg₂ hΦz
  obtain ⟨η, hη, Ψ, hΨ, hΨf⟩ := extend_ball_path hr hf
  refine ⟨min r η, lt_min hr hη, (min_le_left _ _).trans hrs, ?_⟩
  intro δ hδ hδε
  refine ⟨fun t ↦ (Φ t).trans (Ψ t), (ambientPath_trans hΦ hΨ).1,
    (ambientPath_trans hΦ hΨ).2.1, (ambientPath_trans hΦ hΨ).2.2, ?_⟩
  intro x hx
  have hx' : (x : StandardSpace n) ∈ Metric.ball 0 r :=
    Metric.ball_subset_ball (hδε.le.trans (min_le_left _ _)) hx
  let y : OpenBall n r := ⟨x, hx'⟩
  have H := hΨf y (Metric.ball_subset_ball (hδε.le.trans (min_le_right _ _)) hx)
  rw [hfst, hlst] at H
  exact H
