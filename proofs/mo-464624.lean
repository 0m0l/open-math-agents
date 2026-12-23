import OMAStatements.S_mo_464624
import Mathlib

namespace OMA.W273d

open OMA.S_mo_464624

lemma kernel_cont : Continuous kernel := by
  unfold kernel
  have h1 : Continuous fun x : ℝ => (1 - x) * Real.log (1 - x) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (Real.continuous_mul_log.add h1))

/-- `G q t = t ^ q * kernel t`. -/
noncomputable def G (q : ℕ) (t : ℝ) : ℝ := t ^ q * kernel t

lemma G_cont (q : ℕ) : Continuous (G q) := (continuous_pow q).mul kernel_cont

/-- Primitive of `G q`. -/
noncomputable def F (q : ℕ) (x : ℝ) : ℝ := ∫ t in (0:ℝ)..x, G q t

/-- Inner integral. -/
noncomputable def Inner (q : ℕ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, y ^ q * kernel (x * y)

lemma F_deriv (q : ℕ) (x : ℝ) : HasDerivAt (F q) (G q x) x :=
  intervalIntegral.integral_hasDerivAt_right ((G_cont q).intervalIntegrable _ _)
    (G_cont q).aestronglyMeasurable.stronglyMeasurableAtFilter (G_cont q).continuousAt

lemma F_cont (q : ℕ) : Continuous (F q) := continuous_iff_continuousAt.mpr
  fun x => (F_deriv q x).continuousAt

lemma Inner_cont (q : ℕ) : Continuous (Inner q) := by
  unfold Inner
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_snd.pow q).mul (kernel_cont.comp (continuous_fst.mul continuous_snd))

lemma pow_Inner (q : ℕ) (x : ℝ) : x ^ (q + 1) * Inner q x = F q x := by
  unfold Inner F
  have h := intervalIntegral.smul_integral_comp_mul_left (G q) (a := 0) (b := 1) x
  rw [mul_zero, mul_one] at h
  rw [← h, smul_eq_mul, pow_succ, mul_comm (x ^ q) x, mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  simp only [G, mul_pow]
  ring

lemma moment_eq (q : ℕ) : moment q = ∫ t in (0:ℝ)..1, G q t := rfl

lemma F_one (q : ℕ) : F q 1 = moment q := rfl

lemma F_zero (q : ℕ) : F q 0 = 0 := by simp [F]

lemma L2 (q i : ℕ) : ∫ t in (0:ℝ)..1, F q t * t ^ i =
    (moment q - moment (q + i + 1)) / ((i : ℝ) + 1) := by
  have hv : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => t ^ (i + 1) / ((i : ℝ) + 1))
      (x ^ i) x := by
    intro x _
    have := (hasDerivAt_pow (i + 1) x).div_const ((i : ℝ) + 1)
    have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
    have e : x ^ i = ((i + 1 : ℕ) : ℝ) * x ^ (i + 1 - 1) / ((i : ℝ) + 1) := by
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    rw [e]
    exact this
  have := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => F_deriv q x) hv
    ((G_cont q).intervalIntegrable _ _) ((continuous_pow i).intervalIntegrable _ _)
  rw [this, F_one, F_zero]
  have e : ∫ x in (0:ℝ)..1, G q x * (x ^ (i + 1) / ((i : ℝ) + 1)) =
      moment (q + i + 1) / ((i : ℝ) + 1) := by
    rw [moment, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [G]
    ring
  rw [e]
  simp
  ring

lemma mixed_eq (p q : ℕ) : mixed p q = ∫ x in (0:ℝ)..1, x ^ p * Inner q x := by
  unfold mixed Inner
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  ring

lemma part1_lt (p q : ℕ) (h : q < p) : mixed p q = divided p q := by
  rw [mixed_eq]
  obtain ⟨i, rfl⟩ : ∃ i, p = q + i + 1 := ⟨p - q - 1, by omega⟩
  have e : ∀ x : ℝ, x ^ (q + i + 1) * Inner q x = F q x * x ^ i := by
    intro x
    rw [← pow_Inner]
    ring
  simp_rw [e]
  rw [L2, divided]
  congr 1
  push_cast
  ring

lemma mixed_symm (p q : ℕ) : mixed p q = mixed q p := by
  unfold mixed
  rw [MeasureTheory.intervalIntegral_intervalIntegral_swap]
  · apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro y _
    simp only
    rw [mul_comm y x]
    ring
  · have hc : Continuous (Function.uncurry fun x y : ℝ => x ^ p * y ^ q * kernel (x * y)) :=
      ((continuous_fst.pow p).mul (continuous_snd.pow q)).mul
        (kernel_cont.comp (continuous_fst.mul continuous_snd))
    refine (hc.continuousOn.integrableOn_compact
      ((isCompact_uIcc (a := (0:ℝ)) (b := 1)).prod (isCompact_uIcc (a := (0:ℝ)) (b := 1)))).mono_set ?_
    apply Set.prod_mono <;> exact Set.uIoc_subset_uIcc

lemma divided_symm (p q : ℕ) : divided p q = divided q p := by
  unfold divided
  rw [← neg_sub (moment q), ← neg_sub (p : ℝ), neg_div_neg_eq]

lemma diff_eq (p : ℕ) : ∀ j i : ℕ, difference (fun i => ∫ t in (0:ℝ)..1, F p t * t ^ i) j i =
    ∫ t in (0:ℝ)..1, F p t * (t ^ i * (1 - t) ^ j) := by
  intro j
  induction j with
  | zero => intro i; simp [difference]
  | succ j ih =>
    intro i
    simp only [difference]
    rw [ih, ih, ← intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro x _
      simp only
      ring
    · exact ((F_cont p).mul ((continuous_pow i).mul ((continuous_const.sub continuous_id).pow j))).intervalIntegrable _ _
    · exact ((F_cont p).mul ((continuous_pow (i+1)).mul ((continuous_const.sub continuous_id).pow j))).intervalIntegrable _ _

lemma part2 (p : ℕ) (hp : 0 < p) : HasSum
    (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p) := by
  have ha : (fun i => divided (p+1+i) p) = fun i => ∫ t in (0:ℝ)..1, F p t * t ^ i := by
    funext i
    rw [L2, divided]
    have : p + i + 1 = p + 1 + i := by ring
    rw [this]
    congr 1
    push_cast
    ring
  rw [ha]
  simp_rw [diff_eq p _ 0, pow_zero, one_mul]
  have hm : mixed p p = ∫ t in (0:ℝ)..1, F p t * t⁻¹ := by
    rw [mixed_eq]
    apply intervalIntegral.integral_congr
    intro x _
    rcases eq_or_ne x 0 with hx | hx
    · subst hx; simp [zero_pow hp.ne']
    · dsimp only
      rw [← pow_Inner, pow_succ]
      field_simp
  rw [hm]
  have hIcont : Continuous fun t => t ^ p * Inner p t := (continuous_pow p).mul (Inner_cont p)
  have key : ∀ t : ℝ, t ≠ 0 → F p t * t⁻¹ = t ^ p * Inner p t := by
    intro t ht
    rw [← pow_Inner, pow_succ]
    field_simp
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => |F p t| * (1 - t) ^ n)
  · intro n
    exact ((F_cont p).mul ((continuous_const.sub continuous_id).pow n)).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 1 - t)]
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact (summable_geometric_of_lt_one (by linarith [ht.2]) (by linarith [ht.1])).mul_left _
  · have h1 : IntervalIntegrable (fun t => |t ^ p * Inner p t|) MeasureTheory.volume 0 1 :=
      (continuous_abs.comp hIcont).intervalIntegrable _ _
    refine h1.congr ?_
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    simp only
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by linarith [ht.2]) (by linarith [ht.1]),
      sub_sub_cancel, ← key t ht.1.ne', abs_mul, abs_inv, abs_of_pos ht.1]
  · refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    have := (hasSum_geometric_of_lt_one (r := 1 - t) (by linarith [ht.2])
      (by linarith [ht.1])).mul_left (F p t)
    rwa [sub_sub_cancel] at this

end OMA.W273d

open OMA.W273d in
theorem OMA.solution : type_of% @OMA.S_mo_464624.main := by
  refine ⟨fun p q _ _ hpq => ?_, part2⟩
  rcases lt_or_gt_of_ne hpq with h | h
  · rw [mixed_symm, divided_symm]
    exact part1_lt q p h
  · exact part1_lt p q h

