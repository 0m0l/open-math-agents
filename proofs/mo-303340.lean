import OMAStatements.S_mo_303340

open MeasureTheory Filter TopologicalSpace
open scoped ENNReal Topology InnerProductSpace BigOperators

namespace OMA.Mo303340

abbrev H := ↥(lp (fun _ : ℕ => ℝ) 2)
abbrev X := EuclideanSpace ℝ (Fin 1)
noncomputable abbrev Y := Lp ℝ ⊤ (volume : Measure X)
noncomputable def e (n : ℕ) : H := lp.single 2 n 1
noncomputable def w (n : ℕ) : H := e 0 + e (n + 1)

@[simp] lemma e_apply (n k : ℕ) : (e n : H) k = if n = k then 1 else 0 := by
  rw [e, lp.single_apply]
  split_ifs with h
  · subst k
    simp
  · rw [Pi.single_eq_of_ne]
    simpa [eq_comm] using h

@[simp] lemma e_norm (n : ℕ) : ‖(e n : H)‖ = 1 := by
  simp [e, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]

lemma inner_e (n : ℕ) (x : H) : ⟪e n, x⟫_ℝ = x n := by
  simp [e, lp.inner_single_left, RCLike.inner_apply]

lemma inner_e_right (n : ℕ) (x : H) : ⟪x, e n⟫_ℝ = x n := by
  rw [← inner_e]
  exact real_inner_comm _ _

lemma w_norm (n : ℕ) : ‖(w n : H)‖ = Real.sqrt 2 := by
  have hs : ‖(w n : H)‖ ^ 2 = 2 := by
    rw [w, norm_add_sq_real, e_norm, e_norm, inner_e, e_apply]
    norm_num
  nlinarith [norm_nonneg (w n : H), Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

lemma H_sep : SeparableSpace H := by
  classical
  let F (s : Finset ℕ) (a : ℕ → ℝ) : H := ∑ i ∈ s, lp.single 2 i (a i)
  let S : Set H := ⋃ s, Set.range (F s)
  have hS : IsSeparable S := IsSeparable.iUnion fun s ↦ isSeparable_range (by
    unfold F
    apply continuous_finsetSum
    intro i _
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 i).continuous.comp (continuous_apply i))
  have hd : Dense S := by
    intro x
    exact mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
      (Eventually.of_forall fun s ↦ Set.mem_iUnion.mpr ⟨s, ⟨fun i ↦ x i, rfl⟩⟩)
  exact isSeparable_univ_iff.mp (hd.closure_eq ▸ hS.closure)

lemma w_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (w n)) atTop (𝓝 (toWeakSpace ℝ H (e 0))) := by
  have hi : Function.Injective (topDualPairing ℝ H).flip := by
    intro a b hab
    apply lp.ext
    funext i
    have hval := LinearMap.congr_fun hab (innerSL ℝ (e i : H))
    change ⟪e i, a⟫_ℝ = ⟪e i, b⟫_ℝ at hval
    simpa only [inner_e] using hval
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hi).mpr
  intro f
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  change Tendsto (fun n ↦ (InnerProductSpace.toDual ℝ H x) (w n)) atTop
    (𝓝 ((InnerProductSpace.toDual ℝ H x) (e 0)))
  simp only [InnerProductSpace.toDual_apply_apply, w, inner_add_right, inner_e_right]
  have ho : Orthonormal ℝ (e : ℕ → H) := ⟨e_norm, fun i j hij ↦ by simp [inner_e, Ne.symm hij]⟩
  have hs : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
    simpa only [inner_e] using ho.inner_products_summable x
  have hz := hs.tendsto_atTop_zero
  have hlim : Tendsto (fun n : ℕ ↦ x (n + 1)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hsqrt := (hz.comp (tendsto_add_atTop_nat 1)).sqrt
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  have hc : Tendsto (fun _ : ℕ ↦ x 0) atTop (𝓝 (x 0)) := tendsto_const_nhds
  simpa using hc.add hlim

noncomputable def k (x : X) : ℕ := ⌊x 0⌋₊

lemma k_meas : Measurable k := (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.nat_floor

lemma row_pos (n : ℕ) : (volume : Measure X) {x | k x = n} ≠ 0 := by
  let U := (EuclideanSpace.proj (0 : Fin 1)) ⁻¹' Set.Ioo (n : ℝ) (n + 1)
  have hop : IsOpen U := isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hne : U.Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ ↦ (n : ℝ) + 1/2), ?_⟩
    change (n : ℝ) < (n : ℝ) + 1/2 ∧ (n : ℝ) + 1/2 < (n : ℝ) + 1
    constructor <;> linarith
  have hsub : U ⊆ {x | k x = n} := by
    intro x hx
    change (n : ℝ) < x 0 ∧ x 0 < (n : ℝ) + 1 at hx
    have hnn : 0 ≤ x 0 := (Nat.cast_nonneg n).trans hx.1.le
    exact (Nat.floor_eq_iff hnn).2 ⟨hx.1.le, hx.2⟩
  exact ne_of_gt ((hop.measure_pos volume hne).trans_le (measure_mono hsub))

lemma norm_upper {g : Y} {C : ℝ} (hC : 0 ≤ C) (h : ∀ᵐ x : X ∂volume, ‖g x‖ ≤ C) : ‖g‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound h)).trans_eq (ENNReal.toReal_ofReal hC)

lemma norm_lower {g : Y} {n : ℕ} {C : ℝ} (h : ∀ᵐ x : X ∂volume, k x = n → C ≤ ‖g x‖) : C ≤ ‖g‖ := by
  have h' : ∀ᵐ x : X ∂volume, ‖g x‖ ≤ ‖g‖ := by
    have hb : ∀ᵐ x : X ∂volume, ‖g x‖ₑ ≤ eLpNorm g ⊤ volume := by
      rw [eLpNorm_exponent_top]
      exact ae_le_eLpNormEssSup
    filter_upwards [hb] with x hx
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) hx)
  by_contra! hn
  apply row_pos n
  rw [show {x : X | k x = n} = {x : X | ¬ k x ≠ n} by ext; simp, ← ae_iff]
  filter_upwards [h, h'] with x hx hx' hk
  exact (not_le_of_gt hn) ((hx hk).trans hx')

noncomputable def funRep (v : H) (x : X) : ℝ := ⟪w (k x), v⟫_ℝ

lemma funRep_bound (v : H) (x : X) : ‖funRep v x‖ ≤ Real.sqrt 2 * ‖v‖ := by
  simpa only [funRep, w_norm] using (norm_inner_le_norm (𝕜 := ℝ) (w (k x)) v)

lemma funRep_mem (v : H) : MemLp (funRep v) ⊤ (volume : Measure X) := by
  have hm : Measurable (fun n : ℕ ↦ ⟪w n, v⟫_ℝ) := measurable_of_countable _
  exact memLp_top_of_bound (hm.comp k_meas).aestronglyMeasurable _ (Eventually.of_forall (funRep_bound v))

noncomputable def asLp (v : H) : Y := (funRep_mem v).toLp _

lemma asLp_ae (v : H) : (asLp v : X → ℝ) =ᵐ[volume] funRep v := (funRep_mem v).coeFn_toLp

noncomputable def operL : H →ₗ[ℝ] Y where
  toFun := asLp
  map_add' v z := by
    apply Lp.ext
    filter_upwards [asLp_ae (v + z), asLp_ae v, asLp_ae z, Lp.coeFn_add (asLp v) (asLp z)] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, h₃, h₄, Pi.add_apply, funRep, inner_add_right]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [asLp_ae (a • v), asLp_ae v, Lp.coeFn_smul a (asLp v)] with x h₁ h₂ h₃
    simp only [RingHom.id_apply, h₁, h₂, h₃, Pi.smul_apply, funRep, inner_smul_right, smul_eq_mul]

lemma asLp_bound (v : H) : ‖asLp v‖ ≤ Real.sqrt 2 * ‖v‖ := by
  apply norm_upper (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  filter_upwards [asLp_ae v] with x hx
  rw [hx]
  exact funRep_bound v x

noncomputable def oper : H →L[ℝ] Y := operL.mkContinuous (Real.sqrt 2) asLp_bound

lemma oper_upper : ‖(oper : H →L[ℝ] Y)‖ ≤ Real.sqrt 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) asLp_bound

lemma w_lower (n : ℕ) : 2 ≤ ‖oper (w n : H)‖ := by
  apply norm_lower (n := n)
  change ∀ᵐ x : X ∂volume, k x = n → 2 ≤ ‖asLp (w n : H) x‖
  filter_upwards [asLp_ae (w n : H)] with x hx hk
  rw [hx, funRep, hk, real_inner_self_eq_norm_sq, w_norm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma oper_norm : ‖(oper : H →L[ℝ] Y)‖ = Real.sqrt 2 := by
  apply le_antisymm oper_upper
  have hb := (w_lower 0).trans ((oper : H →L[ℝ] Y).le_opNorm (w 0))
  rw [w_norm] at hb
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))
  calc
    Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    _ ≤ _ := hb

lemma w_eq (n : ℕ) : ‖oper (w n : H)‖ = ‖(oper : H →L[ℝ] Y)‖ * ‖(w n : H)‖ := by
  apply le_antisymm (oper.le_opNorm _)
  simpa only [oper_norm, w_norm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using (w_lower n)

lemma e_upper : ‖oper (e 0 : H)‖ ≤ 1 := by
  apply norm_upper zero_le_one
  change ∀ᵐ x : X ∂volume, ‖asLp (e 0 : H) x‖ ≤ 1
  filter_upwards [asLp_ae (e 0 : H)] with x hx
  rw [hx, funRep, w, inner_add_left, inner_e, inner_e, e_apply, e_apply]
  simp

end OMA.Mo303340

open OMA.Mo303340

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_303340.main) := by
  intro h
  have hC := @h H inferInstance inferInstance inferInstance H_sep 1 ⊤ inferInstance (by norm_num) le_top oper
  have hm := hC.mem_of_tendsto w_weak (Eventually.of_forall fun n ↦ ⟨w n, w_eq n, rfl⟩)
  obtain ⟨v, hv, he⟩ := hm
  have hv' := (toWeakSpace ℝ H).injective he
  subst v
  change ‖oper (e 0 : H)‖ = ‖(oper : H →L[ℝ] Y)‖ * ‖(e 0 : H)‖ at hv
  rw [e_norm, mul_one, oper_norm] at hv
  have hs : (1 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact (not_le_of_gt hs) (hv ▸ e_upper)
