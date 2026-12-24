import OMAStatements.S_mo_112245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_112245.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K V _ _ _ N hN
    have hNN : N * N = 0 := by rwa [sq] at hN
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker]
      exact congrArg (fun f : Module.End K V ↦ f v) hNN
    · calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
        _ = 1 := by rw [hNN, sub_zero]
    · intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih]
        calc (1 + (k : K) • N) * (1 + N)
            = 1 + (k : K) • N + N + (k : K) • (N * N) := by
                simp only [mul_add, add_mul, one_mul, mul_one, Algebra.smul_mul_assoc]
                abel
          _ = 1 + ((k : K) + 1) • N := by rw [hNN, smul_zero, add_zero, add_smul, one_smul]; abel
          _ = 1 + ((k + 1 : ℕ) : K) • N := by push_cast; rfl
  · intro K _ N hN
    have hdet : N.det = 0 := by
      have hsq : N.det ^ 2 = 0 := by rw [← Matrix.det_pow, hN, Matrix.det_fin_two]; simp
      exact sq_eq_zero_iff.mp hsq
    have h00 : N 0 0 * N 0 0 + N 0 1 * N 1 0 = 0 := by
      have := congrFun (congrFun hN 0) 0
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : N 1 0 * N 0 1 + N 1 1 * N 1 1 = 0 := by
      have := congrFun (congrFun hN 1) 1
      simpa [sq, Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : N 0 1 * (N 0 0 + N 1 1) = 0 := by
      have := congrFun (congrFun hN 0) 1
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination this
    have h10 : N 1 0 * (N 0 0 + N 1 1) = 0 := by
      have := congrFun (congrFun hN 1) 0
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination this
    have htr : N.trace = 0 := by
      rw [Matrix.trace_fin_two]
      by_contra hne
      have hb : N 0 1 = 0 := (mul_eq_zero.mp h01).resolve_right hne
      have hc : N 1 0 = 0 := (mul_eq_zero.mp h10).resolve_right hne
      simp [hb, hc] at h00 h11
      exact hne (by rw [h00, h11, add_zero])
    exact ⟨htr, hdet⟩
  · intro q hq0 hq1
    have hlog_neg : Real.log ‖q‖ < 0 := Real.log_neg hq0 hq1
    have hlog_ne : Real.log ‖q‖ ≠ 0 := hlog_neg.ne
    constructor
    · intro a b hab
      have hnorm : ‖q‖ ^ a = ‖q‖ ^ b := by
        have := congrArg norm hab; simpa [norm_zpow] using this
      have hlog := congrArg Real.log hnorm
      simp only [Real.log_zpow] at hlog
      have : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ hlog_ne hlog
      exact_mod_cast this
    · intro z
      have hz_pos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr z.ne_zero
      let k0 : ℤ := -⌊Real.log ‖(z : ℂ)‖ / Real.log ‖q‖⌋
      have hmem : ∀ k : ℤ,
          (‖q‖ < ‖(z : ℂ) * q ^ k‖ ∧ ‖(z : ℂ) * q ^ k‖ ≤ 1) ↔
          k = k0 := fun k ↦ by
        have hpos : 0 < ‖(z : ℂ) * q ^ k‖ := by
          rw [norm_mul, norm_zpow]; exact mul_pos hz_pos (zpow_pos hq0 k)
        have hiff : (‖q‖ < ‖(z : ℂ) * q ^ k‖ ∧ ‖(z : ℂ) * q ^ k‖ ≤ 1) ↔
            (Real.log ‖q‖ < Real.log ‖(z : ℂ)‖ + (k : ℝ) * Real.log ‖q‖ ∧
             Real.log ‖(z : ℂ)‖ + (k : ℝ) * Real.log ‖q‖ ≤ 0) := by
          rw [← Real.log_lt_log_iff hq0 hpos, ← Real.log_le_log_iff hpos (by norm_num : (0 : ℝ) < 1),
            Real.log_one, norm_mul, norm_zpow, Real.log_mul hz_pos.ne' (zpow_pos hq0 k).ne',
            Real.log_zpow]
        rw [hiff]
        have hdiv : (Real.log ‖q‖ < Real.log ‖(z : ℂ)‖ + (k : ℝ) * Real.log ‖q‖ ∧
            Real.log ‖(z : ℂ)‖ + (k : ℝ) * Real.log ‖q‖ ≤ 0) ↔
            ((-k : ℤ) : ℝ) ≤ Real.log ‖(z : ℂ)‖ / Real.log ‖q‖ ∧
            Real.log ‖(z : ℂ)‖ / Real.log ‖q‖ < ((-k : ℤ) : ℝ) + 1 := by
          push_cast
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨?_, ?_⟩
            · rw [le_div_iff_of_neg hlog_neg]; linarith
            · rw [div_lt_iff_of_neg hlog_neg]; linarith
          · rintro ⟨h1, h2⟩
            rw [le_div_iff_of_neg hlog_neg] at h1
            rw [div_lt_iff_of_neg hlog_neg] at h2
            exact ⟨by linarith, by linarith⟩
        rw [hdiv, ← Int.floor_eq_iff]
        dsimp only [k0]
        omega
      exact ⟨k0, (hmem k0).mpr rfl, fun k hk ↦ (hmem k).mp hk⟩
  · intro p ℓ a b hp hℓ hne G H _ _ _ _ hG hH φ g
    have hd1 : orderOf (φ g) ∣ p ^ a :=
      dvd_trans (orderOf_map_dvd φ g) (hG ▸ orderOf_dvd_card)
    have hd2 : orderOf (φ g) ∣ ℓ ^ b := hH ▸ orderOf_dvd_card
    have hcop : Nat.Coprime (p ^ a) (ℓ ^ b) :=
      ((Nat.coprime_primes hp hℓ).mpr hne).pow a b
    have h1 : orderOf (φ g) ∣ 1 := hcop ▸ Nat.dvd_gcd hd1 hd2
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1)
