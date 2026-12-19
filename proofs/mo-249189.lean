import OMAStatements.S_mo_249189

/-!
Abstract Wiener measure by growing finite-dimensional subspaces.
For the original question see https://mathoverflow.net/questions/249189.
For the measurable-norm and Gaussian series construction see Nathaniel Eldredge,
Analysis and Probability on Infinite-Dimensional Spaces, Theorem 4.44,
https://arxiv.org/abs/1607.03591.
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BigOperators ENNReal Topology RealInnerProductSpace ProbabilityTheory NNReal

namespace OMA

section Exhaustion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private def cumulative (S : ℕ → Submodule ℝ H) : ℕ → Submodule ℝ H
  | 0 => S 0
  | n + 1 => cumulative S n ⊔ S (n + 1)

private theorem cumulative_mono (S : ℕ → Submodule ℝ H) :
    Monotone (cumulative S) :=
  monotone_nat_of_le_succ (fun _ ↦ le_sup_left)

private theorem le_cumulative (S : ℕ → Submodule ℝ H) (n : ℕ) :
    S n ≤ cumulative S n := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_sup_right

private theorem cumulative_finite (S : ℕ → Submodule ℝ H)
    (hS : ∀ n, FiniteDimensional ℝ (S n)) (n : ℕ) :
    FiniteDimensional ℝ (cumulative S n) := by
  induction n with
  | zero => exact hS 0
  | succ n ih =>
    change FiniteDimensional ℝ ↥(cumulative S n ⊔ S (n + 1))
    let _ := ih
    let _ := hS (n + 1)
    infer_instance

private def radius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem radius_pos (n : ℕ) : 0 < radius n :=
  pow_pos (by norm_num) _

private theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

open OMA.S_mo_249189

private theorem controlled_exhaustion
    [SeparableSpace H] {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] (i : H →L[ℝ] B) (hi : HasMeasurableNorm i) :
    ∃ V : ℕ → Submodule ℝ H, (∀ n, FiniteDimensional ℝ (V n)) ∧ Monotone V ∧
      Dense (⋃ n, (V n : Set H)) ∧
      ∀ n m (v : Fin m → H), Orthonormal ℝ v → (∀ j, v j ∈ (V n)ᗮ) →
        (finiteGaussian i v : Measure B) {b | radius n < ‖b‖} ≤ ENNReal.ofReal (radius n) := by
  classical
  choose dim u hu ht using fun n : ℕ ↦ hi (radius n) (radius_pos n)
  let S : ℕ → Submodule ℝ H :=
    fun n ↦ Submodule.span ℝ (Set.range (u n)) ⊔ ℝ ∙ denseSeq H n
  have hS (n : ℕ) : FiniteDimensional ℝ (S n) := by
    let _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (u n))
    change FiniteDimensional ℝ ↥(Submodule.span ℝ (Set.range (u n)) ⊔ ℝ ∙ denseSeq H n)
    infer_instance
  refine ⟨cumulative S, cumulative_finite S hS, cumulative_mono S, ?_, ?_⟩
  · apply (denseRange_denseSeq H).mono
    rintro x ⟨n, rfl⟩
    have hm : denseSeq H n ∈ ℝ ∙ denseSeq H n := Submodule.subset_span (Set.mem_singleton _)
    exact Set.mem_iUnion.2 ⟨n, le_cumulative S n
      (Submodule.mem_sup.2 ⟨0, Submodule.zero_mem _, _, hm, zero_add _⟩)⟩
  · intro n m v hv horth
    refine ht n m v hv (fun j k ↦ ?_)
    have hk' : u n k ∈ Submodule.span ℝ (Set.range (u n)) :=
      Submodule.subset_span (Set.mem_range_self k)
    have hk : u n k ∈ cumulative S n := le_cumulative S n
      (Submodule.mem_sup.2 ⟨_, hk', 0, Submodule.zero_mem _, add_zero _⟩)
    exact inner_eq_zero_symm.1 (horth j _ hk)

end Exhaustion

section Gaussian

open OMA.S_mo_249189

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]

private def basisVector (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (k : Fin (Module.finrank ℝ V)) : H := stdOrthonormalBasis ℝ V k

private theorem basisVector_orthonormal (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    Orthonormal ℝ (basisVector V) :=
  (stdOrthonormalBasis ℝ V).orthonormal

private theorem basisVector_span (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    Submodule.span ℝ (Set.range (basisVector V)) = V := by
  have he : Set.range (basisVector V) = V.subtype '' (Set.range (stdOrthonormalBasis ℝ V)) :=
    Set.range_comp V.subtype (stdOrthonormalBasis ℝ V)
  have hs : Submodule.span ℝ (Set.range (stdOrthonormalBasis ℝ V)) = ⊤ :=
    (stdOrthonormalBasis ℝ V).toBasis.span_eq
  rw [he, ← Submodule.map_span, hs, Submodule.map_top, Submodule.range_subtype]

private theorem finiteGaussian_eq_stdGaussian [MeasurableSpace H] [BorelSpace H]
    (i : H →L[ℝ] B) (V : Submodule ℝ H) [FiniteDimensional ℝ V] :
    (finiteGaussian i (basisVector V) : Measure B) =
      (stdGaussian V).map (i.comp V.subtypeL) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis (stdOrthonormalBasis ℝ V),
    Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.pi _).map _ = _
  congr 1
  funext x
  simp [basisVector, map_sum]

private theorem finiteGaussian_scalar
    (i : H →L[ℝ] B) (V : Submodule ℝ H) [FiniteDimensional ℝ V] (l : StrongDual ℝ B) :
    ((finiteGaussian i (basisVector V) : Measure B).map l) =
      gaussianReal 0 (‖(l.comp i).comp V.subtypeL‖ ^ 2 : ℝ).toNNReal := by
  let _ : MeasurableSpace H := borel H
  let _ : BorelSpace H := ⟨rfl⟩
  rw [finiteGaussian_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
  change (stdGaussian V).map ((l.comp i).comp V.subtypeL) = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]

private theorem wiener_unique [CompleteSpace B] [SeparableSpace B]
    (i : H →L[ℝ] B) {μ ν : ProbabilityMeasure B}
    (hμ : ∀ l : StrongDual ℝ B, (μ : Measure B).map l =
      gaussianReal 0 (‖l.comp i‖ ^ 2 : ℝ).toNNReal)
    (hν : ∀ l : StrongDual ℝ B, (ν : Measure B).map l =
      gaussianReal 0 (‖l.comp i‖ ^ 2 : ℝ).toNNReal) :
    μ = ν := by
  apply Subtype.ext
  have hm : IsProbabilityMeasure (μ : Measure B) := μ.prop
  have hn : IsProbabilityMeasure (ν : Measure B) := ν.prop
  exact Measure.ext_of_charFunDual (μ := (μ : Measure B)) (ν := (ν : Measure B)) (by
    funext l
    have a := charFun_map_eq_charFunDual_smul (μ := (μ : Measure B)) l 1
    have b := charFun_map_eq_charFunDual_smul (μ := (ν : Measure B)) l 1
    simp only [hμ, hν, one_smul] at a b
    exact a.symm.trans b)

end Gaussian

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem norm_dual_restrict (l : StrongDual ℝ H) (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] :
    ‖l.comp V.subtypeL‖ = ‖V.starProjection ((InnerProductSpace.toDual ℝ H).symm l)‖ := by
  let z := (InnerProductSpace.toDual ℝ H).symm l
  let a := (InnerProductSpace.toDual ℝ V).symm (l.comp V.subtypeL)
  let b := V.orthogonalProjectionOnto z
  have hEq (v : V) : ⟪a, v⟫ = ⟪b, v⟫ := by
    rw [show ⟪a, v⟫ = l (v : H) from InnerProductSpace.toDual_symm_apply,
      show ⟪b, v⟫ = ⟪z, (v : H)⟫ from V.inner_orthogonalProjectionOnto_eq_of_mem_right v z,
      show ⟪z, (v : H)⟫ = l (v : H) from InnerProductSpace.toDual_symm_apply]
  have hab : a = b := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, hEq, sub_self]
  calc
    ‖l.comp V.subtypeL‖ = ‖a‖ := ((InnerProductSpace.toDual ℝ V).symm.norm_map _).symm
    _ = ‖b‖ := congrArg norm hab
    _ = _ := rfl

omit [CompleteSpace H] in
private theorem projection_sup_of_orthogonal (V W : Submodule ℝ H)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hW : W ≤ Vᗮ) (x : H) :
    (V ⊔ W).starProjection x = V.starProjection x + W.starProjection x := by
  have hv : V.starProjection x ∈ V := Submodule.coe_mem (V.orthogonalProjectionOnto x)
  have hw : W.starProjection x ∈ W := Submodule.coe_mem (W.orthogonalProjectionOnto x)
  have hsum : V.starProjection x + W.starProjection x ∈ V ⊔ W :=
    Submodule.mem_sup.2 ⟨_, hv, _, hw, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hsum ?_
  intro y hy
  obtain ⟨v, hv', w, hw', rfl⟩ := Submodule.mem_sup.1 hy
  have hv0 : ⟪x - V.starProjection x, v⟫ = 0 := V.starProjection_inner_eq_zero x v hv'
  have hw0 : ⟪x - W.starProjection x, w⟫ = 0 := W.starProjection_inner_eq_zero x w hw'
  have hvw : ⟪W.starProjection x, v⟫ = 0 := (Submodule.mem_orthogonal' _ _).1 (hW hw) v hv'
  have hwv : ⟪V.starProjection x, w⟫ = 0 := (hW hw') _ hv
  simp only [inner_sub_left, inner_add_left, inner_add_right, hvw, hwv] at hv0 hw0 ⊢
  linarith

private theorem norm_dual_sup_sq (l : StrongDual ℝ H) (V W : Submodule ℝ H)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hW : W ≤ Vᗮ) :
    ‖l.comp (V ⊔ W).subtypeL‖ ^ 2 = ‖l.comp V.subtypeL‖ ^ 2 + ‖l.comp W.subtypeL‖ ^ 2 := by
  let z := (InnerProductSpace.toDual ℝ H).symm l
  have horth : ⟪V.starProjection z, W.starProjection z⟫ = 0 :=
    (hW (Submodule.coe_mem (W.orthogonalProjectionOnto z))) _ (Submodule.coe_mem (V.orthogonalProjectionOnto z))
  rw [norm_dual_restrict, norm_dual_restrict, norm_dual_restrict,
    projection_sup_of_orthogonal V W hW]
  simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real horth

omit [CompleteSpace H] in
private theorem projection_tendsto (V : ℕ → Submodule ℝ H)
    [∀ n, FiniteDimensional ℝ (V n)] (hV : Monotone V) (hD : Dense (⋃ n, (V n : Set H))) (z : H) :
    Tendsto (fun n ↦ (V n).starProjection z) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.2 (fun ε hε ↦ ?_)
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.1 (hD z) ε hε
  obtain ⟨n, hx⟩ := Set.mem_iUnion.1 hx
  filter_upwards [eventually_ge_atTop n] with m hm
  have hx' : x ∈ V m := hV hm hx
  calc
    dist ((V m).starProjection z) z = ‖z - (V m).starProjection z‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ ‖z - x‖ := by
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, fun t ⟨a, ha⟩ ↦ ha ▸ norm_nonneg _⟩ (⟨x, hx'⟩ : V m)
    _ < ε := by simpa only [dist_eq_norm] using hd

private theorem norm_dual_tendsto (V : ℕ → Submodule ℝ H) [∀ n, FiniteDimensional ℝ (V n)]
    (hV : Monotone V) (hD : Dense (⋃ n, (V n : Set H))) (l : StrongDual ℝ H) :
    Tendsto (fun n ↦ ‖l.comp (V n).subtypeL‖) atTop (𝓝 ‖l‖) := by
  simp_rw [norm_dual_restrict]
  simpa only [LinearIsometryEquiv.norm_map] using
    (projection_tendsto V hV hD ((InnerProductSpace.toDual ℝ H).symm l)).norm

end Projection

section Coupling

open OMA.S_mo_249189

variable {H B Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private def block (V : ℕ → Submodule ℝ H) : ℕ → Submodule ℝ H
  | 0 => V 0
  | n + 1 => (V n)ᗮ ⊓ V (n + 1)

omit [CompleteSpace H] in
private theorem block_finite (V : ℕ → Submodule ℝ H) [∀ n, FiniteDimensional ℝ (V n)] (n : ℕ) :
    FiniteDimensional ℝ (block V n) := by
  cases n with
  | zero => exact inferInstanceAs (FiniteDimensional ℝ (V 0))
  | succ n => exact Submodule.finiteDimensional_of_le (show block V (n + 1) ≤ V (n + 1) from inf_le_right)

omit [CompleteSpace H] in
private theorem block_orth (V : ℕ → Submodule ℝ H) (n : ℕ) : block V (n + 1) ≤ (V n)ᗮ :=
  inf_le_left

private def sampleSum {E : Type*} [AddCommMonoid E] (X : ℕ → Ω → E) (n : ℕ) : Ω → E :=
  ∑ k ∈ Finset.range (n + 1), X k

omit [NormedSpace ℝ B] in
private theorem measurable_sampleSum [SeparableSpace B] (X : ℕ → Ω → B) (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (sampleSum X n) := by
  have he : sampleSum X n = fun ω ↦ ∑ k ∈ Finset.range (n + 1), X k ω := by
    funext ω
    simp only [sampleSum, Finset.sum_apply]
  rw [he]
  exact Finset.measurable_sum _ (fun k _ ↦ hX k)

omit [IsProbabilityMeasure P] in
private theorem sampleSum_scalar (i : H →L[ℝ] B) (V : ℕ → Submodule ℝ H)
    [∀ n, FiniteDimensional ℝ (V n)] [∀ n, FiniteDimensional ℝ (block V n)] (hV : Monotone V)
    (X : ℕ → Ω → B) (hX : ∀ k, Measurable (X k)) (hInd : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (finiteGaussian i (basisVector (block V k)) : Measure B) P)
    (l : StrongDual ℝ B) (n : ℕ) :
    HasLaw (l ∘ sampleSum X n)
      (gaussianReal 0 (‖(l.comp i).comp (V n).subtypeL‖ ^ 2 : ℝ).toNNReal) P := by
  let Y : ℕ → Ω → ℝ := fun k ↦ l ∘ X k
  have hY (k : ℕ) : Measurable (Y k) := l.continuous.measurable.comp (hX k)
  have hIndY : iIndepFun Y P := hInd.comp (fun _ ↦ l) (fun _ ↦ l.continuous.measurable)
  have hYLaw (k : ℕ) :
      HasLaw (Y k) (gaussianReal 0 (‖(l.comp i).comp (block V k).subtypeL‖ ^ 2 : ℝ).toNNReal) P :=
    (show HasLaw l (gaussianReal 0 (‖(l.comp i).comp (block V k).subtypeL‖ ^ 2 : ℝ).toNNReal)
      (finiteGaussian i (basisVector (block V k)) : Measure B) from
      ⟨l.continuous.measurable.aemeasurable, finiteGaussian_scalar i (block V k) l⟩).comp (hLaw k)
  have heq : l ∘ sampleSum X n = sampleSum Y n := by
    funext ω
    simp [Function.comp_def, Y, sampleSum, Finset.sum_apply]
  rw [heq]
  clear heq
  induction n with
  | zero =>
    rw [show sampleSum Y 0 = Y 0 by simp [sampleSum]]
    exact hYLaw 0
  | succ n ih =>
    have hI := hIndY.indepFun_finsetSum_of_notMem hY
      (s := Finset.range (n + 1)) (i := n + 1) (by simp)
    have hsum := hI.hasLaw_add ih (hYLaw (n + 1))
    rw [gaussianReal_conv_gaussianReal, add_zero] at hsum
    have hvar : (‖(l.comp i).comp (V n).subtypeL‖ ^ 2 : ℝ).toNNReal +
        (‖(l.comp i).comp (block V (n + 1)).subtypeL‖ ^ 2 : ℝ).toNNReal =
        (‖(l.comp i).comp (V (n + 1)).subtypeL‖ ^ 2 : ℝ).toNNReal := by
      rw [← Real.toNNReal_add (sq_nonneg _) (sq_nonneg _), ← norm_dual_sup_sq _ _ _ (block_orth V n),
        show V n ⊔ block V (n + 1) = V (n + 1) from
          Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (hV (Nat.le_succ _))]
    rw [hvar] at hsum
    simpa only [sampleSum, Finset.sum_range_succ] using hsum

private theorem sampleSum_law [CompleteSpace B] [SeparableSpace B]
    (i : H →L[ℝ] B) (V : ℕ → Submodule ℝ H)
    [∀ n, FiniteDimensional ℝ (V n)] [∀ n, FiniteDimensional ℝ (block V n)] (hV : Monotone V)
    (X : ℕ → Ω → B) (hX : ∀ k, Measurable (X k)) (hInd : iIndepFun X P)
    (hLaw : ∀ k, HasLaw (X k) (finiteGaussian i (basisVector (block V k)) : Measure B) P) (n : ℕ) :
    HasLaw (sampleSum X n) (finiteGaussian i (basisVector (V n)) : Measure B) P := by
  have hF := measurable_sampleSum X hX n
  let μ := P.map (sampleSum X n)
  let ν := finiteGaussian i (basisVector (V n))
  have hμ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hF.aemeasurable
  have hν : IsProbabilityMeasure (ν : Measure B) := ν.prop
  refine ⟨hF.aemeasurable, Measure.ext_of_charFunDual (μ := μ) (ν := (ν : Measure B)) ?_⟩
  funext l
  have he : (μ.map l) = (ν : Measure B).map l := by
    have h₁ := (sampleSum_scalar i V hV X hX hInd hLaw l n).map_eq
    have h₂ := finiteGaussian_scalar i (V n) l
    unfold μ
    rw [Measure.map_map l.continuous.measurable hF, h₁, h₂]
  have a := charFun_map_eq_charFunDual_smul (μ := μ) l 1
  have b := charFun_map_eq_charFunDual_smul (μ := (ν : Measure B)) l 1
  simp only [he, one_smul] at a b
  exact a.symm.trans b

end Coupling

section GaussianLimits

private def normalScale (c : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (c ^ 2).toNNReal, inferInstance⟩

private theorem normalScale_law (c : ℝ) :
    HasLaw (fun x : ℝ ↦ c * x) (normalScale c : Measure ℝ) (gaussianReal 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  change (gaussianReal 0 1).map (c * ·) = gaussianReal 0 (c ^ 2).toNNReal
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  apply NNReal.eq
  simp [sq_nonneg]

private theorem normalScale_tendsto {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) :
    Tendsto (fun n ↦ normalScale (a n)) atTop (𝓝 (normalScale a₀)) := by
  have h := tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (normalScale_law (a n)).aemeasurable) (normalScale_law a₀).aemeasurable
    (Eventually.of_forall (fun x ↦ ha.mul_const x))
  have t := h.tendsto
  have he (n : ℕ) :
      (⟨(gaussianReal 0 1).map (fun x : ℝ ↦ a n * x),
        Measure.isProbabilityMeasure_map (normalScale_law (a n)).aemeasurable⟩ :
        ProbabilityMeasure ℝ) = normalScale (a n) := Subtype.ext (normalScale_law (a n)).map_eq
  have he₀ :
      (⟨(gaussianReal 0 1).map (fun x : ℝ ↦ a₀ * x),
        Measure.isProbabilityMeasure_map (normalScale_law a₀).aemeasurable⟩ :
        ProbabilityMeasure ℝ) = normalScale a₀ := Subtype.ext (normalScale_law a₀).map_eq
  simpa only [he, he₀] using t

variable {B Ω : Type*} [NormedAddCommGroup B] [CompleteSpace B] [MeasurableSpace Ω]
  {P : Measure Ω}

private theorem geometric_block_series (X : ℕ → Ω → B)
    (ht : ∀ n, P {ω | radius n < ‖X (n + 1) ω‖} ≤ ENNReal.ofReal (radius n)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleSum X n ω) atTop (𝓝 (∑' j, X j ω)) := by
  have hs : Summable radius := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have he : (∑' n, P {ω | radius n < ‖X (n + 1) ω‖}) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum ht)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (radius_pos n).le) hs]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem he] with ω hω
  have hnorm : ∀ᶠ n in atTop, ‖X (n + 1) ω‖ ≤ radius n :=
    hω.mono (fun n hn ↦ not_lt.1 hn)
  have hsum : Summable (fun j ↦ X j ω) :=
    (summable_nat_add_iff 1).1 (hs.of_norm_bounded_eventually_nat hnorm)
  have hf := hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have he : (fun n ↦ sampleSum X n ω) =
      (fun n : ℕ ↦ ∑ j ∈ Finset.range n, X j ω) ∘ (fun n : ℕ ↦ n + 1) := by
    funext n
    simp only [sampleSum, Finset.sum_apply, Function.comp_apply]
  rw [he]
  exact hf

end GaussianLimits

section Wiener

open OMA.S_mo_249189

variable {H B : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B] [SeparableSpace B]
  [MeasurableSpace B] [BorelSpace B]

private theorem weak_limit (i : H →L[ℝ] B) (V : ℕ → Submodule ℝ H)
    [∀ n, FiniteDimensional ℝ (V n)] (hV : Monotone V) (hD : Dense (⋃ n, (V n : Set H)))
    (hcontrol : ∀ n m (v : Fin m → H), Orthonormal ℝ v → (∀ j, v j ∈ (V n)ᗮ) →
      (finiteGaussian i v : Measure B) {b | radius n < ‖b‖} ≤ ENNReal.ofReal (radius n)) :
    ∃ μ : ProbabilityMeasure B,
      (∀ l : StrongDual ℝ B, (μ : Measure B).map l = gaussianReal 0 (‖l.comp i‖ ^ 2 : ℝ).toNNReal) ∧
      Tendsto (fun n ↦ finiteGaussian i (basisVector (V n))) atTop (𝓝 μ) := by
  let hfin : ∀ n, FiniteDimensional ℝ (block V n) := block_finite V
  let W : ℕ → Submodule ℝ H := block V
  let μW : ℕ → Measure B := fun n ↦ finiteGaussian i (basisVector (W n))
  have hPr (n : ℕ) : IsProbabilityMeasure (μW n) := (finiteGaussian i (basisVector (W n))).prop
  obtain ⟨Ω, m, P, X, hX, hLaw, hInd, hP⟩ := exists_hasLaw_indepFun (fun _ : ℕ ↦ B) μW
  have ht (n : ℕ) : P {ω | radius n < ‖X (n + 1) ω‖} ≤ ENNReal.ofReal (radius n) := by
    have hm : MeasurableSet {b : B | radius n < ‖b‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    rw [(hLaw (n + 1)).measure_eq hm]
    exact hcontrol n _ (basisVector (W (n + 1))) (basisVector_orthonormal (W (n + 1)))
      (fun j ↦ block_orth V n (Submodule.coe_mem (stdOrthonormalBasis ℝ (W (n + 1)) j)))
  let G : Ω → B := fun ω ↦ ∑' j, X j ω
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleSum X n ω) atTop (𝓝 (G ω)) :=
    geometric_block_series X ht
  have hFm (n : ℕ) : AEMeasurable (sampleSum X n) P :=
    (measurable_sampleSum X hX n).aemeasurable
  have hGm : AEMeasurable G P := aemeasurable_of_tendsto_metrizable_ae' hFm hlim
  let μ : ProbabilityMeasure B := ⟨P.map G, Measure.isProbabilityMeasure_map hGm⟩
  have hlaw (n : ℕ) :
      (⟨P.map (sampleSum X n), Measure.isProbabilityMeasure_map (hFm n)⟩ : ProbabilityMeasure B) =
        finiteGaussian i (basisVector (V n)) :=
    Subtype.ext (sampleSum_law i V hV X hX hInd hLaw n).map_eq
  have hd : Tendsto (fun n ↦ finiteGaussian i (basisVector (V n))) atTop (𝓝 μ) := by
    have h := (tendstoInDistribution_of_ae_tendsto hFm hGm hlim).tendsto
    simpa only [hlaw] using h
  refine ⟨μ, ?_, hd⟩
  intro l
  have hc := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hd l.continuous
  have hEq (n : ℕ) :
      (finiteGaussian i (basisVector (V n))).map l.continuous.measurable.aemeasurable =
        normalScale ‖(l.comp i).comp (V n).subtypeL‖ :=
    Subtype.ext (finiteGaussian_scalar i (V n) l)
  let f : ℕ → ProbabilityMeasure ℝ := fun n ↦ normalScale ‖(l.comp i).comp (V n).subtypeL‖
  let target : ProbabilityMeasure ℝ := μ.map l.continuous.measurable.aemeasurable
  let normal : ProbabilityMeasure ℝ := normalScale ‖l.comp i‖
  have hf₀ : Tendsto f atTop (𝓝 target) := by
    have hfEq : (fun n ↦ (finiteGaussian i (basisVector (V n))).map
      l.continuous.measurable.aemeasurable) = f := funext hEq
    rw [hfEq] at hc
    exact hc
  have hf₁ : Tendsto f atTop (𝓝 normal) :=
    normalScale_tendsto (norm_dual_tendsto V hV hD (l.comp i))
  have he : target = normal := tendsto_nhds_unique (f := f) (l := atTop) hf₀ hf₁
  exact congrArg (fun p : ProbabilityMeasure ℝ ↦ (p : Measure ℝ)) he

end Wiener

end OMA

open OMA OMA.S_mo_249189 in
theorem OMA.solution : type_of% @OMA.S_mo_249189.main := by
  intro H B _ _ _ _ _ _ _ _ _ _ i _ _ hi
  obtain ⟨V, hfinite, hV, hD, hctrl⟩ := controlled_exhaustion i hi
  let dim : ℕ → ℕ := fun n ↦ Module.finrank ℝ (V n)
  let v : (n : ℕ) → Fin (dim n) → H := fun n ↦ basisVector (V n)
  obtain ⟨μ, hμ, hlim⟩ := weak_limit i V hV hD hctrl
  have hspan (n : ℕ) : Submodule.span ℝ (Set.range (v n)) = V n := basisVector_span (V n)
  have hcmp : IsCompact (closure (Set.range (fun n ↦ finiteGaussian i (v n)))) :=
    hlim.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert μ _) hlim.isCompact_insert_range.isClosed)
  have hti : IsTightMeasureSet (Set.range (fun n ↦ (finiteGaussian i (v n) : Measure B))) := by
    have h := isTightMeasureSet_of_isCompact_closure hcmp
    convert h using 1
    ext m
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨finiteGaussian i (v n), ⟨n, rfl⟩, rfl⟩
    · rintro ⟨ν, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
  refine ⟨dim, v, fun n ↦ basisVector_orthonormal (V n), ?_, ?_, ?_, hti, hcmp, ?_, ?_⟩
  · simpa only [hspan] using hV
  · simpa only [hspan] using hD
  · intro ε hε
    obtain ⟨n, hn⟩ := (radius_tendsto.eventually_lt_const hε).exists
    refine ⟨n, fun m w hw horth ↦ ?_⟩
    have ho (j : Fin m) : w j ∈ (V n)ᗮ := by
      have hle : V n ≤ (ℝ ∙ w j)ᗮ := by
        rw [← hspan n, Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (horth j k)
      exact (Submodule.mem_orthogonal' _ _).2 (fun u hu ↦
        Submodule.mem_orthogonal_singleton_iff_inner_right.1 (hle hu))
    exact ((measure_mono (fun x hx ↦ hn.trans hx : {b : B | ε < ‖b‖} ⊆
      {b : B | radius n < ‖b‖})).trans (hctrl n m w hw ho)).trans (ENNReal.ofReal_le_ofReal hn.le)
  · exact ⟨μ, hμ, fun ν hν ↦ wiener_unique i hν hμ⟩
  · intro ν hν
    rwa [wiener_unique i hν hμ]

