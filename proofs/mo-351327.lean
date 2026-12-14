import OMAStatements.S_mo_351327

open MeasureTheory Set Function Filter Complex
open scoped BigOperators Topology Interval Real

namespace OMA.S_mo_351327

private local instance : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

private theorem radix_pos {a : ℕ → ℕ} (ha : ∀ j, 1 < a j) (j : ℕ) :
    0 < radixProduct a j := by
  unfold radixProduct
  exact Finset.prod_pos (fun i _ => (Nat.zero_lt_one.trans (ha i)))

private noncomputable def evalGenerator (a : ℕ → ℕ) (j : ℕ) : Solenoid a →+ UnitAddCircle where
  toFun χ := χ (generator a j)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem evalGenerator_continuous (a : ℕ → ℕ) (j : ℕ) :
    Continuous (evalGenerator a j) :=
  (continuous_apply (generator a j)).comp ContinuousAddMonoidHom.isClosedEmbedding_coe.continuous

private theorem evalGenerator_surjective {a : ℕ → ℕ} (ha : ∀ j, 1 < a j) (j : ℕ) :
    Surjective (evalGenerator a j) := by
  intro z
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
  let χ : Solenoid a := {
    toFun := fun r => ((t * ((radixProduct a j : ℝ) * ((r : ℚ) : ℝ)) : ℝ) : UnitAddCircle)
    map_zero' := by simp
    map_add' := fun x y => by
      change ((t * ((radixProduct a j : ℝ) * (((x : ℚ) + (y : ℚ) : ℚ) : ℝ)) : ℝ) : UnitAddCircle) = _
      simp only [Rat.cast_add, mul_add, AddCircle.coe_add]
    continuous_toFun := continuous_of_discreteTopology }
  refine ⟨χ, ?_⟩
  have hA : (radixProduct a j : ℝ) ≠ 0 := by exact_mod_cast (radix_pos ha j).ne'
  change ((t * ((radixProduct a j : ℝ) * ((((radixProduct a j : ℚ))⁻¹ : ℚ) : ℝ)) : ℝ) : UnitAddCircle) = _
  rw [Rat.cast_inv, Rat.cast_natCast, mul_inv_cancel₀ hA, mul_one]

private local instance (a : ℕ → ℕ) : (normalizedHaar a).IsAddHaarMeasure := by
  unfold normalizedHaar
  infer_instance

private theorem evalGenerator_measurePreserving {a : ℕ → ℕ} (ha : ∀ j, 1 < a j) (j : ℕ) :
    MeasurePreserving (evalGenerator a j) (normalizedHaar a) (AddCircle.haarAddCircle (T := 1)) := by
  apply AddMonoidHom.measurePreserving (evalGenerator_continuous a j) (evalGenerator_surjective ha j)
  calc
    normalizedHaar a univ = 1 := Measure.addHaarMeasure_self
    _ = AddCircle.haarAddCircle (T := 1) univ := measure_univ.symm

private noncomputable def dirichlet (n : ℕ) (z : UnitAddCircle) : ℂ :=
  ∑ l ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), fourier (T := 1) l z

private noncomputable def wave (l : ℤ) (t : ℝ) : ℂ := exp ((↑((l : ℝ) * (2 * Real.pi) * t) : ℂ) * I)

private theorem wave_continuous (l : ℤ) : Continuous (wave l) := by unfold wave; fun_prop

private theorem fourier_wave (l : ℤ) (t : ℝ) : fourier (T := 1) l (t : UnitAddCircle) = wave l t := by
  rw [fourier_coe_apply, wave]
  congr 1
  push_cast
  simp only [div_one]
  ring

private theorem wave_norm (l : ℤ) (t : ℝ) : ‖wave l t‖ = 1 := norm_exp_ofReal_mul_I _

private theorem wave_add (l m : ℤ) (t : ℝ) : wave (l + m) t = wave l t * wave m t := by
  unfold wave
  rw [← exp_add]
  congr 1
  push_cast
  ring

private theorem norm_shift (n : ℕ) (t : ℝ) :
    ‖dirichlet n (t : UnitAddCircle)‖ = ‖∑ k ∈ Finset.range (2 * n + 1), wave (k : ℤ) t‖ := by
  have he : wave (n : ℤ) t * dirichlet n (t : UnitAddCircle) =
      ∑ k ∈ Finset.range (2 * n + 1), wave (k : ℤ) t := by
    unfold dirichlet
    simp only [fourier_wave, Finset.mul_sum, ← wave_add]
    refine Finset.sum_bij (fun l _ => (l + (n : ℤ)).toNat) ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_range]
      omega
    · intro l hl m hm heq
      rw [Finset.mem_Icc] at hl hm
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨(k : ℤ) - (n : ℤ), by rw [Finset.mem_Icc]; omega, by omega⟩
    · intro l hl
      rw [Finset.mem_Icc] at hl
      congr 1
      omega
  rw [← he, norm_mul, wave_norm, one_mul]

private theorem integral_weighted_sine (k : ℕ) (hk : 0 < k) :
    (∫ t in (0 : ℝ)..1, -t * Real.sin ((k : ℝ) * (2 * Real.pi) * t)) =
      (k : ℝ)⁻¹ / (2 * Real.pi) := by
  let w : ℝ := (k : ℝ) * (2 * Real.pi)
  have hw : w ≠ 0 := by dsimp [w]; positivity
  let F : ℝ → ℝ := fun t => (t * Real.cos (w * t) - Real.sin (w * t) / w) / w
  have hd (t : ℝ) : HasDerivAt F (-t * Real.sin (w * t)) t := by
    have h := (hasDerivAt_id t).const_mul w
    have hs := h.sin.div_const w
    have hc := (hasDerivAt_id t).mul h.cos
    convert (hc.sub hs).div_const w using 1 <;> first
      | rfl
      | simp only [id_eq, mul_one, one_mul]; field_simp [hw] <;> ring
  change (∫ t in (0 : ℝ)..1, -t * Real.sin (w * t)) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous fun t : ℝ => -t * Real.sin (w * t)).intervalIntegrable 0 1)]
  have hs : Real.sin w = 0 := by simpa [w] using Real.sin_nat_mul_two_pi_sub 0 k
  have hc : Real.cos w = 1 := Real.cos_nat_mul_two_pi k
  simp only [F, mul_one, zero_mul, mul_zero, hs, hc, Real.sin_zero, zero_div, sub_zero]
  change 1 / ((k : ℝ) * (2 * Real.pi)) = _
  have hk' : (k : ℝ) ≠ 0 := by positivity
  field_simp [hk', Real.pi_ne_zero]

private theorem circle_lower_bound (n : ℕ) :
    (harmonic (2 * n) : ℝ) / (2 * Real.pi) ≤
      ∫ t in (0 : ℝ)..1, ‖dirichlet n (t : UnitAddCircle)‖ := by
  let S : ℝ → ℂ := fun t => ∑ k ∈ Finset.range (2 * n + 1), wave (k : ℤ) t
  have hSc : Continuous S := continuous_finsetSum _ fun k _ => wave_continuous k
  have hsin : ∀ t : ℝ, -t * (S t).im =
      ∑ k ∈ Finset.range (2 * n + 1), -t * Real.sin ((k : ℝ) * (2 * Real.pi) * t) := by
    intro t
    simp only [S, Complex.im_sum, Finset.mul_sum, wave, exp_ofReal_mul_I_im, Int.cast_natCast]
  have hintegral : (∫ t in (0 : ℝ)..1, -t * (S t).im) =
      (harmonic (2 * n) : ℝ) / (2 * Real.pi) := by
    simp_rw [hsin]
    rw [intervalIntegral.integral_finsetSum]
    · rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, intervalIntegral.integral_zero, add_zero]
      simp_rw [integral_weighted_sine _ (Nat.succ_pos _), ← Finset.sum_div]
      congr 1
      simp [harmonic]
    · intro k hk
      exact (by fun_prop : Continuous fun t : ℝ => -t * Real.sin ((k : ℝ) * (2 * Real.pi) * t)).intervalIntegrable 0 1
  rw [← hintegral]
  simp_rw [norm_shift]
  change (∫ t in (0 : ℝ)..1, -t * (S t).im) ≤ ∫ t in (0 : ℝ)..1, ‖S t‖
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_id.neg.mul (Complex.continuous_im.comp hSc)).intervalIntegrable _ _)
    (hSc.norm.intervalIntegrable _ _)
  intro t ht
  have ht₀ : 0 ≤ t := ht.1
  have ht₁ : t ≤ 1 := ht.2
  calc
    -t * (S t).im = t * (-(S t).im) := neg_mul_comm _ _
    _ ≤ t * ‖S t‖ := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) ht₀
    _ ≤ ‖S t‖ := mul_le_of_le_one_left (norm_nonneg _) ht₁

private theorem kernel_norm_eq {a : ℕ → ℕ} (ha : ∀ j, 1 < a j) (c : ℕ → ℕ) (j : ℕ) :
    (∫ χ, ‖kernel a c j χ‖ ∂(normalizedHaar a)) =
      ∫ t in (0 : ℝ)..1, ‖dirichlet (c j) (t : UnitAddCircle)‖ := by
  let f : UnitAddCircle → ℝ := fun z => ‖dirichlet (c j) z‖
  have hf : Continuous f := (continuous_finsetSum _ fun k _ => (fourier (T := 1) k).continuous).norm
  have hmp := evalGenerator_measurePreserving ha j
  change (∫ χ, f (evalGenerator a j χ) ∂(normalizedHaar a)) = _
  rw [← integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable, hmp.map_eq,
    AddCircle.integral_haarAddCircle]
  simpa using (UnitAddCircle.intervalIntegral_preimage 0 f).symm

private theorem unbounded_kernel (a c : ℕ → ℕ) (ha : ∀ j, 1 < a j)
    (hlim : Tendsto (fun j => (c j : ℝ) / radixProduct a j) atTop atTop) (C : ℝ) :
    ∃ j, C < ∫ χ, ‖kernel a c j χ‖ ∂(normalizedHaar a) := by
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp ((2 * Real.pi) * C))
  obtain ⟨j, hj⟩ := (hlim.eventually_ge_atTop (L : ℝ)).exists
  have hA : (1 : ℝ) ≤ radixProduct a j := by exact_mod_cast (radix_pos ha j)
  have hLc : (L : ℝ) ≤ c j := hj.trans (div_le_self (Nat.cast_nonneg _) hA)
  have hlog : (2 * Real.pi) * C < Real.log ((2 * c j + 1 : ℕ) : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    exact hL.trans_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) (c j)])
  have hstrict : C < (harmonic (2 * c j) : ℝ) / (2 * Real.pi) := by
    apply (lt_div_iff₀ (by positivity)).2
    rw [mul_comm C]
    exact hlog.trans_le (log_add_one_le_harmonic _)
  exact ⟨j, hstrict.trans_le ((circle_lower_bound (c j)).trans_eq (kernel_norm_eq ha c j).symm)⟩

end OMA.S_mo_351327

open OMA.S_mo_351327

theorem OMA.solution : type_of% @OMA.S_mo_351327.main := by
  intro a c ha _ _ hlim C
  exact unbounded_kernel a c ha hlim C
