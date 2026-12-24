import OMAStatements.S_mo_366487
import Mathlib

open Polynomial OMA.S_mo_366487

lemma h366_norootQ (x : ℚ) : ¬ (11 * x ^ 2 + 7 * x + 1 = 0) := by
  intro h
  have h5 : ((22 * x + 7 : ℚ) : ℝ) ^ 2 = 5 := by
    have : (22 * x + 7) ^ 2 = (5 : ℚ) := by linear_combination 44 * h
    exact_mod_cast this
  have hirr := Nat.prime_five.irrational_sqrt
  apply hirr
  have hs : √(5 : ℝ) = |((22 * x + 7 : ℚ) : ℝ)| := by
    rw [← h5, Real.sqrt_sq_eq_abs]
  refine ⟨|22 * x + 7|, ?_⟩
  push_cast at hs ⊢
  rw [hs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366487.main) := by
  intro h
  set p : ℤ[X] := C 11 * X ^ 2 + C 7 * X + C 1 with hp
  have hdeg : p.natDegree = 2 := natDegree_quadratic (by norm_num)
  set s : ℂ := ((√(5 : ℝ) : ℝ) : ℂ) with hsdef
  have hs : s ^ 2 = 5 := by
    rw [hsdef, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs
    norm_num at hs
  have hdegC : (p.map (Int.castRingHom ℂ)).natDegree = 2 := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
  have hroot : ∀ z : ℂ, z = (-7 + s) / 22 ∨ z = (-7 - s) / 22 →
      (p.map (Int.castRingHom ℂ)).IsRoot z := by
    intro z hz
    rw [IsRoot.def, eval_map, hp]
    simp
    rcases hz with rfl | rfl
    · linear_combination (1 / 44 : ℂ) * hs
    · linear_combination (1 / 44 : ℂ) * hs
  have hprim : p.IsPrimitive := by
    intro r hr
    rw [Polynomial.C_dvd_iff_dvd_coeff] at hr
    have := hr 0
    rw [hp] at this
    simp at this
    exact isUnit_of_dvd_one this
  have hirr : Irreducible (p.map (Int.castRingHom ℚ)) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [natDegree_map_eq_of_injective (RingHom.injective_int _), hdeg]
      simp
    · intro x hx
      apply h366_norootQ x
      rw [IsRoot.def, eval_map, hp] at hx
      simp at hx
      linear_combination hx
  have hab : (-7 + s) / 22 ≠ (-7 - s) / 22 := by
    intro h'
    apply hs0
    linear_combination 11 * h'
  have key := h p _ _ hprim hirr (by rw [hdeg]) (hroot _ (Or.inl rfl)) (hroot _ (Or.inr rfl)) hab
  rw [hdeg] at key
  -- the Mahler measure is at most 19
  have hM : (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 19 := by
    refine (mahlerMeasure_le_sum_norm_coeff _).trans ?_
    rw [Polynomial.sum_over_range _ (fun n => norm_zero), hdegC]
    simp [Finset.sum_range_succ, coeff_map, hp, coeff_X, coeff_one]
    norm_num
  set M := (p.map (Int.castRingHom ℂ)).mahlerMeasure with hMdef
  have hM0 : 0 ≤ M := mahlerMeasure_nonneg _
  have hnorm : ‖(-7 + s) / 22 - (-7 - s) / 22‖ = √5 / 11 := by
    rw [show (-7 + s) / 22 - (-7 - s) / 22 = s / 11 by ring, norm_div, hsdef, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    norm_num
  rw [hnorm] at key
  simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at key
  rw [← Real.sqrt_eq_rpow] at key
  -- key : √5 / 11 ≥ 1 / √M
  have hMpos : 0 < M := by
    apply mahlerMeasure_pos_of_ne_zero
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [hdegC]
    norm_num
  have hsq : 0 < √M := Real.sqrt_pos.2 hMpos
  have h1 : 1 ≤ √5 / 11 * √M := by
    rw [ge_iff_le, div_le_iff₀ hsq] at key
    linarith
  have h2 : √5 * √M ≤ √5 * √19 := by
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hM) (Real.sqrt_nonneg _)
  have h3 : √(5 : ℝ) * √19 < 11 := by
    rw [← Real.sqrt_mul (by norm_num)]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have : √5 / 11 * √M < 1 := by
    have : √5 / 11 * √M = (√5 * √M) / 11 := by ring
    rw [this, div_lt_one (by norm_num)]
    linarith
  linarith
