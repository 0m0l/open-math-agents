import OMAStatements.S_mo_430841
import Mathlib

open OMA.S_mo_430841

theorem OMA.solution : type_of% @OMA.S_mo_430841.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Fiber diffeomorphism ℝ^n ≃ B(0, r)
    intro n r p v hr
    have hnn_p : 0 ≤ normSqR n p := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h1p : 0 < 1 + normSqR n p := by linarith
    have hsq1 : (Real.sqrt (1 + normSqR n p)) ^ 2 = 1 + normSqR n p := Real.sq_sqrt h1p.le
    have hnorm_to : normSqR n (toBall n r p) = r ^ 2 * normSqR n p / (1 + normSqR n p) := by
      unfold normSqR toBall
      have hterm : ∀ j : Fin n, (r / Real.sqrt (1 + normSqR n p) * p j) ^ 2 =
          r ^ 2 / (1 + normSqR n p) * (p j) ^ 2 := fun j => by
        rw [mul_pow, div_pow, hsq1]
      simp_rw [hterm, ← Finset.mul_sum]; unfold normSqR; ring
    have hlt : normSqR n (toBall n r p) < r ^ 2 := by
      rw [hnorm_to, div_lt_iff₀ h1p]; nlinarith
    have hleft : fromBall n r (toBall n r p) = p := by
      funext j
      unfold fromBall toBall
      have hdiff : r ^ 2 - normSqR n (toBall n r p) = r ^ 2 / (1 + normSqR n p) := by
        rw [hnorm_to]; field_simp [h1p.ne']; ring
      have hdiff' : r ^ 2 - normSqR n (fun j => r / Real.sqrt (1 + normSqR n p) * p j) =
          r ^ 2 / (1 + normSqR n p) := hdiff
      rw [hdiff', Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
      have hs : 0 < Real.sqrt (1 + normSqR n p) := Real.sqrt_pos.mpr h1p
      field_simp [hr.ne', hs.ne']
    have hright : normSqR n v < r ^ 2 → toBall n r (fromBall n r v) = v := fun hv => by
      have hd : 0 < r ^ 2 - normSqR n v := by linarith
      have hsq2 : (Real.sqrt (r ^ 2 - normSqR n v)) ^ 2 = r ^ 2 - normSqR n v := Real.sq_sqrt hd.le
      have hnorm_from : normSqR n (fromBall n r v) = normSqR n v / (r ^ 2 - normSqR n v) := by
        unfold normSqR fromBall
        have hterm : ∀ j : Fin n, (1 / Real.sqrt (r ^ 2 - normSqR n v) * v j) ^ 2 =
            1 / (r ^ 2 - normSqR n v) * (v j) ^ 2 := fun j => by
          rw [mul_pow, div_pow, one_pow, hsq2]
        simp_rw [hterm, ← Finset.mul_sum]; unfold normSqR; ring
      funext j; unfold toBall fromBall
      have hsum : 1 + normSqR n (fromBall n r v) = r ^ 2 / (r ^ 2 - normSqR n v) := by
        rw [hnorm_from]; field_simp [hd.ne']; ring
      have hsum' : 1 + normSqR n (fun j => 1 / Real.sqrt (r ^ 2 - normSqR n v) * v j) =
          r ^ 2 / (r ^ 2 - normSqR n v) := hsum
      rw [hsum', Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]
      have hs : 0 < Real.sqrt (r ^ 2 - normSqR n v) := Real.sqrt_pos.mpr hd
      field_simp [hr.ne', hs.ne']
    exact ⟨hlt, hleft, hright⟩
  · -- (2) Stein exhaustion compatibility and strict convexity
    intro n q₁ p₁ q₂ p₂
    dsimp only
    have hcan : (∑ j : Fin n, (p₁ j * q₂ j + -q₁ j * p₂ j)) = canSymp n q₁ p₁ q₂ p₂ := by
      unfold canSymp; exact Finset.sum_congr rfl fun j _ => by ring
    have hpara : normSqR n (fun j => (q₁ j + q₂ j) / 2) +
        normSqR n (fun j => (q₁ j - q₂ j) / 2) = (normSqR n q₁ + normSqR n q₂) / 2 := by
      unfold normSqR
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hnn : 0 ≤ normSqR n (fun j => (q₁ j - q₂ j) / 2) :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    refine ⟨hcan, fun R => by constructor <;> intro h <;> linarith, by linarith, fun hne => ?_⟩
    have hex : ∃ j : Fin n, q₁ j ≠ q₂ j := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    have hpos : 0 < normSqR n (fun j => (q₁ j - q₂ j) / 2) := by
      unfold normSqR
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
        ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr hj₀) (by norm_num))⟩
    linarith
  · -- (3) Wirtinger positivity for holomorphic curves in ℂ^n
    intro n w
    dsimp only
    have hnorm : (∑ j : Fin n, Complex.normSq (w j)) = ∑ j : Fin n, Complex.normSq (Complex.I * w j) :=
      Finset.sum_congr rfl fun j _ => by rw [map_mul, Complex.normSq_I, one_mul]
    have horth : (∑ j : Fin n, ((w j).re * (Complex.I * w j).re + (w j).im * (Complex.I * w j).im)) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [Complex.mul_re, Complex.mul_im]; ring
    have hwirt : (∑ j : Fin n, ((w j).re * (Complex.I * w j).im - (w j).im * (Complex.I * w j).re)) =
        ∑ j : Fin n, Complex.normSq (w j) :=
      Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
    refine ⟨hnorm, horth, hwirt, fun hne => ?_⟩
    rw [hwirt]
    have hex : ∃ j : Fin n, w j ≠ 0 := by
      by_contra h; push Not at h; exact hne (funext h)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hj₀⟩
