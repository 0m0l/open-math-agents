import OMAStatements.S_mo_436282
import Mathlib

open OMA.S_mo_436282

theorem OMA.solution : type_of% @OMA.S_mo_436282.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Bessel weight interpolation factorization
    intro n s₀ s₁ θ ξ
    unfold besselWt
    have hpos : 0 < 1 + ∑ i : Fin n, (ξ i) ^ 2 := by
      have : 0 ≤ ∑ i : Fin n, (ξ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    rw [← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
    congr 1; ring
  · -- (2) Log-convexity / H_2^s interpolation via weighted Young's inequality
    intro m w a s₀ s₁ θ hw hθ0 hθ1
    set A : ℝ := ∑ k : Fin m, w k ^ s₀ * (a k) ^ 2
    set B : ℝ := ∑ k : Fin m, w k ^ s₁ * (a k) ^ 2
    have hA_nn : 0 ≤ A := Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _)
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _)
    have h1θ : 0 < 1 - θ := by linarith
    by_cases hA0 : A = 0
    · have hall : ∀ k : Fin m, a k = 0 := fun k => by
        have hle : w k ^ s₀ * (a k) ^ 2 ≤ A :=
          Finset.single_le_sum (f := fun j : Fin m => w j ^ s₀ * (a j) ^ 2)
            (fun j _ => mul_nonneg (Real.rpow_pos_of_pos (hw j) _).le (sq_nonneg _)) (Finset.mem_univ k)
        have hterm0 : w k ^ s₀ * (a k) ^ 2 = 0 :=
          le_antisymm (hA0 ▸ hle) (mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _))
        have hsq0 : (a k) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (Real.rpow_pos_of_pos (hw k) _).ne'
        exact sq_eq_zero_iff.mp hsq0
      simp [hall, hA0, Real.zero_rpow h1θ.ne']
    · by_cases hB0 : B = 0
      · have hall : ∀ k : Fin m, a k = 0 := fun k => by
          have hle : w k ^ s₁ * (a k) ^ 2 ≤ B :=
            Finset.single_le_sum (f := fun j : Fin m => w j ^ s₁ * (a j) ^ 2)
              (fun j _ => mul_nonneg (Real.rpow_pos_of_pos (hw j) _).le (sq_nonneg _)) (Finset.mem_univ k)
          have hterm0 : w k ^ s₁ * (a k) ^ 2 = 0 :=
            le_antisymm (hB0 ▸ hle) (mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _))
          have hsq0 : (a k) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_left (Real.rpow_pos_of_pos (hw k) _).ne'
          exact sq_eq_zero_iff.mp hsq0
        simp [hall, hB0, Real.zero_rpow hθ0.ne']
      · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        have hnorm : ∑ k : Fin m, (w k ^ s₀ * (a k) ^ 2 / A) ^ (1 - θ) * (w k ^ s₁ * (a k) ^ 2 / B) ^ θ ≤ 1 := by
          calc ∑ k : Fin m, (w k ^ s₀ * (a k) ^ 2 / A) ^ (1 - θ) * (w k ^ s₁ * (a k) ^ 2 / B) ^ θ
              ≤ ∑ k : Fin m, ((1 - θ) * (w k ^ s₀ * (a k) ^ 2 / A) + θ * (w k ^ s₁ * (a k) ^ 2 / B)) :=
                Finset.sum_le_sum fun k _ => Real.geom_mean_le_arith_mean2_weighted h1θ.le hθ0.le
                  (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _)) hA_pos.le)
                  (div_nonneg (mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _)) hB_pos.le)
                  (by ring)
            _ = (1 - θ) * (∑ k : Fin m, w k ^ s₀ * (a k) ^ 2 / A) + θ * (∑ k : Fin m, w k ^ s₁ * (a k) ^ 2 / B) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            _ = (1 - θ) * (A / A) + θ * (B / B) := by
                rw [← Finset.sum_div, ← Finset.sum_div]
            _ = 1 := by rw [div_self hA_pos.ne', div_self hB_pos.ne']; ring
        have hterm_eq : ∀ k : Fin m,
            w k ^ ((1 - θ) * s₀ + θ * s₁) * (a k) ^ 2 =
            (A ^ (1 - θ) * B ^ θ) * ((w k ^ s₀ * (a k) ^ 2 / A) ^ (1 - θ) * (w k ^ s₁ * (a k) ^ 2 / B) ^ θ) := by
          intro k
          have hnn0 : 0 ≤ w k ^ s₀ * (a k) ^ 2 := mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _)
          have hnn1 : 0 ≤ w k ^ s₁ * (a k) ^ 2 := mul_nonneg (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _)
          rw [Real.div_rpow hnn0 hA_pos.le, Real.div_rpow hnn1 hB_pos.le]
          have hcancel : (A ^ (1 - θ) * B ^ θ) *
              ((w k ^ s₀ * (a k) ^ 2) ^ (1 - θ) / A ^ (1 - θ) * ((w k ^ s₁ * (a k) ^ 2) ^ θ / B ^ θ)) =
              (w k ^ s₀ * (a k) ^ 2) ^ (1 - θ) * (w k ^ s₁ * (a k) ^ 2) ^ θ := by
            have hAp : A ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
            have hBp : B ^ θ ≠ 0 := (Real.rpow_pos_of_pos hB_pos _).ne'
            field_simp
          rw [hcancel, Real.mul_rpow (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _),
            Real.mul_rpow (Real.rpow_pos_of_pos (hw k) _).le (sq_nonneg _),
            ← Real.rpow_mul (hw k).le, ← Real.rpow_mul (hw k).le]
          have ha_comb : ((a k) ^ 2) ^ (1 - θ) * ((a k) ^ 2) ^ θ = (a k) ^ 2 := by
            by_cases ha : (a k) ^ 2 = 0
            · rw [ha, Real.zero_rpow h1θ.ne', zero_mul]
            · have hap : 0 < (a k) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha)
              rw [← Real.rpow_add hap, show (1 - θ) + θ = 1 by ring, Real.rpow_one]
          calc w k ^ ((1 - θ) * s₀ + θ * s₁) * (a k) ^ 2
              = (w k ^ (s₀ * (1 - θ)) * w k ^ (s₁ * θ)) * (((a k) ^ 2) ^ (1 - θ) * ((a k) ^ 2) ^ θ) := by
                rw [← Real.rpow_add (hw k), ha_comb]; congr 2; ring
            _ = _ := by ring
        calc ∑ k : Fin m, w k ^ ((1 - θ) * s₀ + θ * s₁) * (a k) ^ 2
            = (A ^ (1 - θ) * B ^ θ) * ∑ k : Fin m, (w k ^ s₀ * (a k) ^ 2 / A) ^ (1 - θ) * (w k ^ s₁ * (a k) ^ 2 / B) ^ θ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => hterm_eq k
          _ ≤ (A ^ (1 - θ) * B ^ θ) * 1 := mul_le_mul_of_nonneg_left hnorm (by positivity)
          _ = A ^ (1 - θ) * B ^ θ := mul_one _
  · -- (3) L^1 - L^∞ interpolation at p = 1 / θ
    intro m a M θ ha hM hM_nn hθ0 hθ1
    have hp1 : 0 < 1 / θ - 1 := by
      have : 1 < 1 / θ := (one_lt_div hθ0).mpr hθ1
      linarith
    have hsum_le : ∑ k : Fin m, (a k) ^ (1 / θ) ≤ M ^ (1 / θ - 1) * ∑ k : Fin m, a k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases hk : a k = 0
      · rw [hk, Real.zero_rpow (by positivity), mul_zero]
      · have hpos : 0 < a k := lt_of_le_of_ne (ha k) (Ne.symm hk)
        have hsplit : (a k) ^ (1 / θ) = (a k) ^ (1 / θ - 1) * a k := by
          conv_lhs => rw [show 1 / θ = (1 / θ - 1) + 1 by ring, Real.rpow_add hpos, Real.rpow_one]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha k) (hM k) hp1.le) (ha k)
    refine ⟨hsum_le, ?_⟩
    have hl_nn : 0 ≤ ∑ k : Fin m, (a k) ^ (1 / θ) := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (ha k) _
    have hpow := Real.rpow_le_rpow hl_nn hsum_le hθ0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hM_nn _) (Finset.sum_nonneg fun k _ => ha k),
      ← Real.rpow_mul hM_nn] at hpow
    have hexp : (1 / θ - 1) * θ = 1 - θ := by field_simp
    rw [hexp, mul_comm] at hpow
    exact hpow
  · -- (4) Sobolev monotonicity
    intro n m s₀ s₁ ξ w a hs hw
    refine ⟨?_, ?_⟩
    · unfold besselWt
      have hge1 : 1 ≤ 1 + ∑ i : Fin n, (ξ i) ^ 2 := by
        have : 0 ≤ ∑ i : Fin n, (ξ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      exact Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
    · exact Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (hw k) hs) (sq_nonneg _)
