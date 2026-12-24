import OMAStatements.S_mo_351327

open OMA.S_mo_351327
open MeasureTheory MeasureTheory.Measure Complex
open scoped BigOperators

namespace OMA.P_mo_351327

noncomputable def D (n : ℕ) (z : UnitAddCircle) : ℂ :=
  ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), fourier l z

lemma D_cont (n : ℕ) : Continuous (D n) := by
  unfold D
  fun_prop

lemma push (a : ℕ → ℕ) (j : ℕ) (ha : 0 < radixProduct a j) :
    Measure.map (fun χ : Solenoid a => χ (generator a j)) (normalizedHaar a) =
      AddCircle.haarAddCircle := by
  let e : Solenoid a →+ UnitAddCircle :=
    { toFun := fun χ => χ (generator a j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have he : Continuous e := continuous_eval_const _
  have hs : Function.Surjective e := by
    intro z
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
    let χ : Solenoid a :=
      { toFun := fun q => (((q.val : ℝ) * ((radixProduct a j : ℝ) * r) : ℝ) : UnitAddCircle)
        map_zero' := by simp
        map_add' := by
          intro x y
          push_cast
          rw [add_mul, AddCircle.coe_add]
        continuous_toFun := continuous_of_discreteTopology }
    refine ⟨χ, ?_⟩
    change (((((radixProduct a j : ℚ)⁻¹ : ℚ) : ℝ) *
      ((radixProduct a j : ℝ) * r) : ℝ) : UnitAddCircle) = _
    congr 1
    push_cast
    field_simp
  haveI : IsAddHaarMeasure (normalizedHaar a) := by
    unfold normalizedHaar
    infer_instance
  haveI : IsAddHaarMeasure (Measure.map e (normalizedHaar a)) :=
    isAddHaarMeasure_map_of_isFiniteMeasure _ e he hs
  change Measure.map e (normalizedHaar a) = _
  symm
  apply (addHaarMeasure_eq_iff ⊤ _).2
  change Measure.map e (normalizedHaar a) Set.univ = 1
  rw [Measure.map_apply he.measurable MeasurableSet.univ, Set.preimage_univ]
  exact addHaarMeasure_self

lemma int_fourier (k : ℤ) (hk : k ≠ 0) :
    (∫ x : ℝ in 0..1, (x : ℂ) * fourier (T := 1) k (x : UnitAddCircle)) =
      (2 * ↑Real.pi * I * k)⁻¹ := by
  let d : ℂ := 2 * ↑Real.pi * I * k
  have hd : d ≠ 0 := by
    unfold d
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) (Int.cast_ne_zero.mpr hk)
  let f : ℝ → ℂ := fun x => ((x : ℂ) / d - 1 / d^2) * fourier (T := 1) k (x : UnitAddCircle)
  have hder (x : ℝ) : HasDerivAt f ((x : ℂ) * fourier (T := 1) k (x : UnitAddCircle)) x := by
    have h₁ : HasDerivAt (fun y : ℝ => (y : ℂ) / d - 1 / d^2) (1 / d) x :=
      (Complex.ofRealCLM.hasDerivAt.div_const d).sub_const _
    have h₂ := hasDerivAt_fourier 1 k x
    rw [show (2 * ↑Real.pi * I * ↑k / (1 : ℝ) : ℂ) = d by simp [d]] at h₂
    convert h₁.mul h₂ using 1
    all_goals first | rfl | (field_simp [hd] <;> ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)]
  · change f 1 - f 0 = d⁻¹
    have he : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period 1
    simp only [f, he, Complex.ofReal_one, Complex.ofReal_zero, AddCircle.coe_zero,
      fourier_eval_zero, mul_one, zero_div, zero_sub]
    ring
  · apply Continuous.intervalIntegrable
    exact Complex.continuous_ofReal.mul ((fourier (T := 1) k).continuous.comp (AddCircle.continuous_mk' 1))

lemma lower (n : ℕ) :
    (∑ k ∈ Finset.range (2*n+1), ((k+1 : ℕ) : ℝ)⁻¹) ≤
      ‖(2 : ℂ) * ↑Real.pi * I‖ * (∫ z : UnitAddCircle, ‖D n z‖ ∂AddCircle.haarAddCircle) := by
  let m : ℤ := (n : ℤ) + 1
  let F : ℝ → ℂ := fun x => (x : ℂ) * fourier m (x : UnitAddCircle) * D n (x : UnitAddCircle)
  have hf (k : ℤ) : Continuous (fun x : ℝ => fourier (T := 1) k (x : UnitAddCircle)) :=
    (fourier (T := 1) k).continuous.comp (AddCircle.continuous_mk' 1)
  have hd : Continuous (fun x : ℝ => D n (x : UnitAddCircle)) :=
    (D_cont n).comp (AddCircle.continuous_mk' 1)
  have hF : Continuous F := (Complex.continuous_ofReal.mul (hf m)).mul hd
  have hG : Continuous (fun x : ℝ => ‖D n (x : UnitAddCircle)‖) := hd.norm
  have heq : (2 * ↑Real.pi * I) * (∫ x in (0:ℝ)..1, F x) =
      (↑(∑ k ∈ Finset.range (2*n+1), ((k+1 : ℕ) : ℝ)⁻¹) : ℂ) := by
    have hpoint : F = fun x : ℝ => ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        (x : ℂ) * fourier (m+l) (x : UnitAddCircle) := by
      funext x
      simp only [F, D, Finset.mul_sum, fourier_add, mul_assoc]
    rw [hpoint, intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · rw [Complex.ofReal_sum]
      symm
      apply Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ) - (n : ℤ))
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro k hk l hl h
        omega
      · intro l hl
        simp only [Finset.mem_Icc] at hl
        refine ⟨(l + n).toNat, ?_, ?_⟩
        · simp only [Finset.mem_range]
          omega
        · omega
      · intro k hk
        have hm : m + ((k : ℤ) - n) = (k : ℤ) + 1 := by dsimp [m]; omega
        rw [hm, int_fourier _ (by omega)]
        push_cast
        field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
    · intro l hl
      apply Continuous.intervalIntegrable
      exact Complex.continuous_ofReal.mul (hf (m+l))
  have hb : ‖∫ x in (0:ℝ)..1, F x‖ ≤ ∫ x in (0:ℝ)..1, ‖D n (x : UnitAddCircle)‖ := by
    apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans
    apply intervalIntegral.integral_mono_on (by norm_num) (hF.norm.intervalIntegrable 0 1) (hG.intervalIntegrable 0 1)
    intro x hx
    have hx' : ‖(x : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
      exact hx.2
    change ‖(x : ℂ) * fourier m (x : UnitAddCircle) * D n (x : UnitAddCircle)‖ ≤ _
    rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) hx'
  have hv : (∫ x in (0:ℝ)..1, ‖D n (x : UnitAddCircle)‖) =
      ∫ z : UnitAddCircle, ‖D n z‖ ∂AddCircle.haarAddCircle := by
    simpa [AddCircle.integral_haarAddCircle] using
      UnitAddCircle.intervalIntegral_preimage 0 (fun z => ‖D n z‖)
  rw [hv] at hb
  have H := congrArg norm heq
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at H
  rw [← H]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

end OMA.P_mo_351327

open OMA.P_mo_351327

theorem OMA.solution : type_of% @OMA.S_mo_351327.main := by
  intro a c ha hc hmono ht C
  by_contra! h
  have hp (j : ℕ) : 1 ≤ radixProduct a j :=
    Finset.one_le_prod fun i hi => by have := ha i; omega
  have bound (j : ℕ) : (∫ z : UnitAddCircle, ‖D (c j) z‖ ∂AddCircle.haarAddCircle) ≤ C := by
    rw [← push a j (by have := hp j; omega),
      integral_map (continuous_eval_const (generator a j)).measurable.aemeasurable
        (D_cont (c j)).norm.aestronglyMeasurable]
    exact h j
  apply (Real.not_summable_natCast_inv)
  apply (summable_nat_add_iff 1).1
  apply summable_of_sum_range_le (c := ‖(2 : ℂ) * ↑Real.pi * I‖ * C) (fun _ => by positivity)
  intro N
  obtain ⟨j, hj⟩ := Filter.eventually_atTop.1 ((Filter.tendsto_atTop.1 ht) (N : ℝ))
  have hj' := hj j le_rfl
  have hN : N ≤ c j := by
    have hp' : (1:ℝ) ≤ radixProduct a j := by exact_mod_cast hp j
    have hh : (c j : ℝ) / radixProduct a j ≤ c j := div_le_self (by positivity) hp'
    exact_mod_cast hj'.trans hh
  calc
    _ ≤ ∑ k ∈ Finset.range (2*c j+1), ((k+1 : ℕ) : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ ≤ _ := (lower (c j)).trans (mul_le_mul_of_nonneg_left (bound j) (norm_nonneg _))
