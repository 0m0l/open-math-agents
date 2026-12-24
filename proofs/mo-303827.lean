import OMAStatements.S_mo_303827
import Mathlib

open OMA.S_mo_303827

theorem OMA.solution : type_of% @OMA.S_mo_303827.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Conformal scaling invariance of the Yamabe energy
    intro n m V R lam hn hV hlam
    unfold yamabeEnergy volTotal
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hnum : (∑ i : Fin m, lam⁻¹ * R i * (lam ^ ((n : ℝ) / 2) * V i)) =
        lam ^ (((n : ℝ) - 2) / 2) * ∑ i : Fin m, R i * V i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hp : lam⁻¹ * lam ^ ((n : ℝ) / 2) = lam ^ (((n : ℝ) - 2) / 2) := by
        rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam]
        congr 1; ring
      calc lam⁻¹ * R i * (lam ^ ((n : ℝ) / 2) * V i)
          = (lam⁻¹ * lam ^ ((n : ℝ) / 2)) * (R i * V i) := by ring
        _ = lam ^ (((n : ℝ) - 2) / 2) * (R i * V i) := by rw [hp]
    have hden_base : (∑ i : Fin m, lam ^ ((n : ℝ) / 2) * V i) =
        lam ^ ((n : ℝ) / 2) * ∑ i : Fin m, V i := (Finset.mul_sum _ _ _).symm
    have hden : (lam ^ ((n : ℝ) / 2) * ∑ i : Fin m, V i) ^ (((n : ℝ) - 2) / (n : ℝ)) =
        lam ^ (((n : ℝ) - 2) / 2) * (∑ i : Fin m, V i) ^ (((n : ℝ) - 2) / (n : ℝ)) := by
      have hVnn : 0 ≤ ∑ i : Fin m, V i := hV.le
      rw [Real.mul_rpow (Real.rpow_nonneg hlam.le _) hVnn, ← Real.rpow_mul hlam.le]
      congr 2; field_simp [hn0]
    rw [hnum, hden_base, hden]
    have hne : lam ^ (((n : ℝ) - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    exact mul_div_mul_left _ _ hne
  · -- (2) Volume conservation, Hamilton-Yamabe entropy monotonicity, rigidity, n=2 Gauss-Bonnet
    intro n m V R D t₀ hn hVpos hVnn hD hV' hR'
    dsimp only
    set rb := avgScal m (V t₀) (R t₀) with hrb_def
    have hsum_RV : (∑ i : Fin m, R t₀ i * V t₀ i) = rb * volTotal m (V t₀) := by
      rw [hrb_def, avgScal, div_mul_cancel₀ _ hVpos.ne']
    have hzero_mean : (∑ i : Fin m, (R t₀ i - rb) * V t₀ i) = 0 := by
      have : (∑ i : Fin m, (R t₀ i - rb) * V t₀ i) =
          (∑ i : Fin m, R t₀ i * V t₀ i) - rb * volTotal m (V t₀) := by
        unfold volTotal
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hVtot_d : HasDerivAt (fun t => volTotal m (V t)) 0 t₀ := by
      unfold volTotal
      have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hV' i)
      have hval : (∑ i : Fin m, -((n : ℝ) / 2) * (R t₀ i - rb) * V t₀ i) = 0 := by
        have : (∑ i : Fin m, -((n : ℝ) / 2) * (R t₀ i - rb) * V t₀ i) =
            -((n : ℝ) / 2) * ∑ i : Fin m, (R t₀ i - rb) * V t₀ i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [this, hzero_mean, mul_zero]
      rwa [hval] at hs
    have hnum_d : HasDerivAt (fun t => ∑ i : Fin m, R t i * V t i)
        (-(((n : ℝ) - 2) / 2) * ∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) t₀ := by
      have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hR' i).fun_mul (hV' i))
      have hval : (∑ i : Fin m, ((R t₀ i * (R t₀ i - rb) + D i) * V t₀ i +
          R t₀ i * (-((n : ℝ) / 2) * (R t₀ i - rb) * V t₀ i))) =
          -(((n : ℝ) - 2) / 2) * ∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i := by
        have hstep : (∑ i : Fin m, ((R t₀ i * (R t₀ i - rb) + D i) * V t₀ i +
            R t₀ i * (-((n : ℝ) / 2) * (R t₀ i - rb) * V t₀ i))) =
            (∑ i : Fin m, V t₀ i * D i) +
            (-(((n : ℝ) - 2) / 2)) * (∑ i : Fin m, R t₀ i * (R t₀ i - rb) * V t₀ i) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have hsq : (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) =
            (∑ i : Fin m, R t₀ i * (R t₀ i - rb) * V t₀ i) -
            rb * (∑ i : Fin m, (R t₀ i - rb) * V t₀ i) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hstep, hD, zero_add, hsq, hzero_mean, mul_zero, sub_zero]
      rwa [hval] at hs
    have hden_d : HasDerivAt (fun t => (volTotal m (V t)) ^ (((n : ℝ) - 2) / (n : ℝ))) 0 t₀ := by
      have h := hVtot_d.rpow_const (p := ((n : ℝ) - 2) / (n : ℝ)) (Or.inl hVpos.ne')
      simpa using h
    have hY_d : HasDerivAt (fun t => yamabeEnergy n m (V t) (R t))
        (-(((n : ℝ) - 2) / 2) * (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) /
          (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ))) t₀ := by
      unfold yamabeEnergy
      have hq := hnum_d.fun_div hden_d (Real.rpow_pos_of_pos hVpos _).ne'
      have hval : (-(((n : ℝ) - 2) / 2) * (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) *
          (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) -
          (∑ i : Fin m, R t₀ i * V t₀ i) * 0) /
          ((volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ))) ^ 2 =
          -(((n : ℝ) - 2) / 2) * (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) /
            (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) := by
        have hne : (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos hVpos _).ne'
        field_simp [hne]; ring
      rwa [hval] at hq
    have hsum_nn : 0 ≤ ∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hVnn i)
    have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hpow_pos : 0 < (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) :=
      Real.rpow_pos_of_pos hVpos _
    have hdiss_le : -(((n : ℝ) - 2) / 2) * (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) /
        (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ hpow_pos.le
      nlinarith
    have hrig : 3 ≤ n → (-(((n : ℝ) - 2) / 2) * (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) /
        (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) = 0 ↔
        ∀ i, 0 < V t₀ i → R t₀ i = rb) := fun hn3 => by
      have hn3' : (0 : ℝ) < (n : ℝ) - 2 := by
        have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
        linarith
      constructor
      · intro h0 i hi
        have hnum0 : -(((n : ℝ) - 2) / 2) * (∑ j : Fin m, (R t₀ j - rb) ^ 2 * V t₀ j) = 0 :=
          (div_eq_zero_iff.mp h0).resolve_right hpow_pos.ne'
        have hs0 : (∑ j : Fin m, (R t₀ j - rb) ^ 2 * V t₀ j) = 0 := by nlinarith
        have hle := Finset.single_le_sum (f := fun j : Fin m => (R t₀ j - rb) ^ 2 * V t₀ j)
          (fun j _ => mul_nonneg (sq_nonneg _) (hVnn j)) (Finset.mem_univ i)
        have hterm0 : (R t₀ i - rb) ^ 2 * V t₀ i = 0 := by
          nlinarith [mul_nonneg (sq_nonneg (R t₀ i - rb)) (hVnn i)]
        have hsq0 : (R t₀ i - rb) ^ 2 = 0 := (mul_eq_zero.mp hterm0).resolve_right hi.ne'
        linarith [sq_eq_zero_iff.mp hsq0]
      · intro hall
        have hs0 : (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rcases eq_or_lt_of_le (hVnn i) with h0 | hpos
          · rw [← h0, mul_zero]
          · rw [hall i hpos]; ring
        rw [hs0]; simp
    have hgb : n = 2 → -(((n : ℝ) - 2) / 2) * (∑ i : Fin m, (R t₀ i - rb) ^ 2 * V t₀ i) /
        (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) = 0 := by
      rintro rfl; simp
    exact ⟨hVtot_d, hY_d, hdiss_le, hrig, hgb⟩
  · -- (3) Homogeneous logistic scalar-curvature ODE R' = R (R - r̄)
    intro R₀ rb t hR0 hrb hden
    dsimp only
    have h0 : rb / (1 + (rb / R₀ - 1) * Real.exp (rb * 0)) = R₀ := by
      simp only [mul_zero, Real.exp_zero, mul_one]
      field_simp [hR0.ne', hrb.ne']; ring
    have hd_den : HasDerivAt (fun s : ℝ => 1 + (rb / R₀ - 1) * Real.exp (rb * s))
        ((rb / R₀ - 1) * (Real.exp (rb * t) * rb)) t := by
      have he := ((hasDerivAt_id' t).const_mul rb).exp
      simpa [mul_assoc] using (he.const_mul (rb / R₀ - 1)).const_add 1
    have hd : HasDerivAt (fun s : ℝ => rb / (1 + (rb / R₀ - 1) * Real.exp (rb * s)))
        (rb / (1 + (rb / R₀ - 1) * Real.exp (rb * t)) *
          (rb / (1 + (rb / R₀ - 1) * Real.exp (rb * t)) - rb)) t := by
      have hq := (hasDerivAt_const t rb).fun_div hd_den hden.ne'
      have hval : (0 * (1 + (rb / R₀ - 1) * Real.exp (rb * t)) -
          rb * ((rb / R₀ - 1) * (Real.exp (rb * t) * rb))) /
          (1 + (rb / R₀ - 1) * Real.exp (rb * t)) ^ 2 =
          rb / (1 + (rb / R₀ - 1) * Real.exp (rb * t)) *
            (rb / (1 + (rb / R₀ - 1) * Real.exp (rb * t)) - rb) := by
        set D := 1 + (rb / R₀ - 1) * Real.exp (rb * t) with hD_def
        have hD_ne : D ≠ 0 := hden.ne'
        have hstep : (rb / R₀ - 1) * Real.exp (rb * t) = D - 1 := by rw [hD_def]; ring
        have hnum : 0 * D - rb * ((rb / R₀ - 1) * (Real.exp (rb * t) * rb)) =
            rb ^ 2 * (1 - D) := by
          linear_combination -rb ^ 2 * hstep
        rw [hnum]
        field_simp [hD_ne]
      rwa [hval] at hq
    have hstat : R₀ = rb → rb / (1 + (rb / R₀ - 1) * Real.exp (rb * t)) = rb := by
      rintro rfl; simp [div_self hrb.ne']
    exact ⟨h0, hd, hstat⟩
  · -- (4) Conformal scaling invariance of the discrete Yamabe quotient
    intro n m a w c u t hn hw ht
    unfold yamabeQuot
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hnum : ((∑ i : Fin m, a i * (t * u i) ^ 2) +
        ∑ i : Fin m, ∑ j : Fin m, c i j * (t * u i - t * u j) ^ 2) =
        t ^ 2 * ((∑ i : Fin m, a i * u i ^ 2) +
          ∑ i : Fin m, ∑ j : Fin m, c i j * (u i - u j) ^ 2) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    have hden_in : (∑ i : Fin m, w i * |t * u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) =
        t ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) *
          ∑ i : Fin m, w i * |u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
      ring
    have hden : (t ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) *
        ∑ i : Fin m, w i * |u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) ^ (((n : ℝ) - 2) / (n : ℝ)) =
        t ^ 2 * (∑ i : Fin m, w i * |u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) ^ (((n : ℝ) - 2) / (n : ℝ)) := by
      have hnn : 0 ≤ ∑ i : Fin m, w i * |u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hnn, ← Real.rpow_mul ht.le]
      have hexp : 2 * (n : ℝ) / ((n : ℝ) - 2) * (((n : ℝ) - 2) / (n : ℝ)) = (2 : ℕ) := by
        push_cast; field_simp [hn0, hn2]
      rw [hexp, Real.rpow_natCast]
    rw [hnum, hden_in, hden]
    exact mul_div_mul_left _ _ (by positivity)
