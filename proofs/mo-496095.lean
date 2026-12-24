import OMAStatements.S_mo_496095

open OMA.S_mo_496095

private lemma rInner_self {n : ℕ} (u : Fin (n + 1) → ℂ) :
    rInner u u = normSqVec u := by
  simp only [rInner, normSqVec]
  apply Finset.sum_congr rfl
  intro j _
  have h : (u j * starRingEnd ℂ (u j)).re = Complex.normSq (u j) := by
    rw [Complex.mul_conj]
    simp
  rw [h, Complex.normSq_eq_norm_sq]

private lemma rInner_symm {n : ℕ} (u v : Fin (n + 1) → ℂ) :
    rInner u v = rInner v u := by
  simp only [rInner]
  apply Finset.sum_congr rfl
  intro j _
  have : (u j * starRingEnd ℂ (v j)).re = (starRingEnd ℂ (u j * starRingEnd ℂ (v j))).re := by
    simp
  rw [this, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  simp [mul_comm]

private lemma rInner_add_left {n : ℕ} (u₁ u₂ v : Fin (n + 1) → ℂ) :
    rInner (fun j => u₁ j + u₂ j) v = rInner u₁ v + rInner u₂ v := by
  simp only [rInner, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [add_mul]

private lemma rInner_sub_left {n : ℕ} (u₁ u₂ v : Fin (n + 1) → ℂ) :
    rInner (fun j => u₁ j - u₂ j) v = rInner u₁ v - rInner u₂ v := by
  simp only [rInner, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [sub_mul]

private lemma rInner_smul_left {n : ℕ} (c : ℝ) (u v : Fin (n + 1) → ℂ) :
    rInner (fun j => (c : ℂ) * u j) v = c * rInner u v := by
  simp only [rInner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc]
  simp

private lemma rInner_sub_right {n : ℕ} (u v₁ v₂ : Fin (n + 1) → ℂ) :
    rInner u (fun j => v₁ j - v₂ j) = rInner u v₁ - rInner u v₂ := by
  rw [rInner_symm, rInner_sub_left, rInner_symm v₁ u, rInner_symm v₂ u]

private lemma rInner_smul_right {n : ℕ} (c : ℝ) (u v : Fin (n + 1) → ℂ) :
    rInner u (fun j => (c : ℂ) * v j) = c * rInner u v := by
  rw [rInner_symm, rInner_smul_left, rInner_symm]

private lemma rInner_add_right {n : ℕ} (u v₁ v₂ : Fin (n + 1) → ℂ) :
    rInner u (fun j => v₁ j + v₂ j) = rInner u v₁ + rInner u v₂ := by
  rw [rInner_symm, rInner_add_left, rInner_symm v₁ u, rInner_symm v₂ u]

theorem OMA.solution : type_of% @OMA.S_mo_496095.main := by
  intro n _ z hz_norm hz_alg
  dsimp only
  set n₁ := gradF z
  set n₂ := fun j => Complex.I * gradF z j
  set t := ‖z (Fin.last n)‖ ^ 2
  set A := 9 * t ^ 2 - 4 * t + 4
  set B := A - t ^ 3
  set g₁ := rInner n₁ z
  set g₂ := rInner n₂ z
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht1 : t ≤ 1 := by
    have hsum : (∑ j : Fin n, ‖z j.castSucc‖ ^ 2) + t = 1 := by
      have := hz_norm
      rw [normSqVec, Fin.sum_univ_castSucc] at this
      exact this
    have hnn : 0 ≤ ∑ j : Fin n, ‖z j.castSucc‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    linarith
  have hA_lb : (32 / 9 : ℝ) ≤ A := by
    simp only [A]; nlinarith [sq_nonneg (3 * t - 2 / 3)]
  have hB_lb : (23 / 9 : ℝ) ≤ B := by
    have ht3 : t ^ 3 ≤ 1 := by nlinarith
    simp only [B]; linarith
  have hA_pos : 0 < A := by linarith
  have hB_pos : 0 < B := by linarith
  have hzz : rInner z z = 1 := by rw [rInner_self, hz_norm]
  have hn₁n₁ : rInner n₁ n₁ = A := by
    rw [rInner_self, normSqVec, Fin.sum_univ_castSucc]
    have hfirst : ∑ j : Fin n, ‖n₁ j.castSucc‖ ^ 2 = 4 * ∑ j : Fin n, ‖z j.castSucc‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [n₁, gradF, Fin.snoc_castSucc, norm_mul, Complex.norm_ofNat, Complex.norm_conj]
      ring
    have hlast : ‖n₁ (Fin.last n)‖ ^ 2 = 9 * t ^ 2 := by
      simp only [n₁, gradF, Fin.snoc_last, norm_mul, norm_pow, Complex.norm_ofNat,
        Complex.norm_conj, t]
      ring
    have hsum : ∑ j : Fin n, ‖z j.castSucc‖ ^ 2 = 1 - t := by
      have := hz_norm
      rw [normSqVec, Fin.sum_univ_castSucc] at this
      linarith
    rw [hfirst, hlast, hsum]
    simp only [A]; ring
  have hn₂n₂ : rInner n₂ n₂ = A := by
    rw [← hn₁n₁, rInner_self, rInner_self, normSqVec, normSqVec]
    apply Finset.sum_congr rfl
    intro j _
    simp only [n₂, norm_mul, Complex.norm_I, one_mul]; rfl
  have hn₁n₂ : rInner n₁ n₂ = 0 := by
    simp only [rInner, n₂]
    apply Finset.sum_eq_zero
    intro j _
    have h : n₁ j * starRingEnd ℂ (Complex.I * n₁ j) = -Complex.I * (n₁ j * starRingEnd ℂ (n₁ j)) := by
      rw [map_mul, Complex.conj_I]; ring
    rw [h, Complex.mul_conj]
    simp
  have h_cx_sum : ∑ j : Fin (n + 1), n₁ j * starRingEnd ℂ (z j) =
      starRingEnd ℂ ((z (Fin.last n)) ^ 3) := by
    rw [Fin.sum_univ_castSucc]
    have hfirst : ∑ j : Fin n, n₁ j.castSucc * starRingEnd ℂ (z j.castSucc) =
        2 * starRingEnd ℂ (∑ j : Fin n, (z j.castSucc) ^ 2) := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [n₁, gradF, Fin.snoc_castSucc, map_pow]
      ring
    have hlast : n₁ (Fin.last n) * starRingEnd ℂ (z (Fin.last n)) =
        3 * starRingEnd ℂ ((z (Fin.last n)) ^ 3) := by
      simp only [n₁, gradF, Fin.snoc_last, map_pow]
      ring
    have hsum_eq : ∑ j : Fin n, (z j.castSucc) ^ 2 = -(z (Fin.last n)) ^ 3 := by
      linear_combination hz_alg
    rw [hfirst, hlast, hsum_eq, map_neg]
    ring
  have hg₁_eq : g₁ = ((z (Fin.last n)) ^ 3).re := by
    change (∑ j : Fin (n + 1), (n₁ j * starRingEnd ℂ (z j)).re) = _
    rw [← Complex.re_sum, h_cx_sum, Complex.conj_re]
  have hg₂_eq : g₂ = ((z (Fin.last n)) ^ 3).im := by
    change (∑ j : Fin (n + 1), (Complex.I * n₁ j * starRingEnd ℂ (z j)).re) = _
    have hmul : ∑ j : Fin (n + 1), Complex.I * n₁ j * starRingEnd ℂ (z j) =
        Complex.I * ∑ j : Fin (n + 1), n₁ j * starRingEnd ℂ (z j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _; ring
    rw [← Complex.re_sum, hmul, h_cx_sum, Complex.I_mul, Complex.conj_im]
    simp
  have hg_sq : g₁ ^ 2 + g₂ ^ 2 = t ^ 3 := by
    rw [hg₁_eq, hg₂_eq]
    have h1 : ((z (Fin.last n)) ^ 3).re ^ 2 + ((z (Fin.last n)) ^ 3).im ^ 2 =
        ‖(z (Fin.last n)) ^ 3‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, norm_pow]
    simp only [t]; ring
  have hdet : A * (A - (g₁ ^ 2 + g₂ ^ 2)) = A * B := by
    rw [hg_sq]
  refine ⟨hA_lb, hB_lb, hn₁n₁, hn₂n₂, hn₁n₂, hg_sq, hdet, ?_⟩
  intro v
  set u₁ : Fin (n + 1) → ℂ := fun j => n₁ j - (g₁ : ℂ) * z j
  set u₂ : Fin (n + 1) → ℂ := fun j => n₂ j - (g₂ : ℂ) * z j
  set q : ℂ := -hessF z v + (normSqVec v : ℂ) * (z (Fin.last n)) ^ 3
  set r₁ := q.re
  set r₂ := q.im
  set gr := g₁ * r₁ + g₂ * r₂
  set c₁ := r₁ / A + gr * g₁ / (A * B)
  set c₂ := r₂ / A + gr * g₂ / (A * B)
  set II_S : Fin (n + 1) → ℂ := fun j => (c₁ : ℂ) * u₁ j + (c₂ : ℂ) * u₂ j
  set II_C : Fin (n + 1) → ℂ := fun j => II_S j - (normSqVec v : ℂ) * z j
  have hu₁z : rInner u₁ z = 0 := by
    simp only [u₁]
    rw [rInner_sub_left, rInner_smul_left, hzz]
    change g₁ - g₁ * 1 = 0; ring
  have hu₂z : rInner u₂ z = 0 := by
    simp only [u₂]
    rw [rInner_sub_left, rInner_smul_left, hzz]
    change g₂ - g₂ * 1 = 0; ring
  have hu₁u₁ : rInner u₁ u₁ = A - g₁ ^ 2 := by
    simp only [u₁]
    rw [rInner_sub_left, rInner_sub_right, rInner_sub_right, rInner_smul_left, rInner_smul_right,
      rInner_smul_left, rInner_smul_right, hn₁n₁, hzz, rInner_symm z n₁]
    change A - g₁ * g₁ - (g₁ * g₁ - g₁ * (g₁ * 1)) = A - g₁ ^ 2; ring
  have hu₂u₂ : rInner u₂ u₂ = A - g₂ ^ 2 := by
    simp only [u₂]
    rw [rInner_sub_left, rInner_sub_right, rInner_sub_right, rInner_smul_left, rInner_smul_right,
      rInner_smul_left, rInner_smul_right, hn₂n₂, hzz, rInner_symm z n₂]
    change A - g₂ * g₂ - (g₂ * g₂ - g₂ * (g₂ * 1)) = A - g₂ ^ 2; ring
  have hu₁u₂ : rInner u₁ u₂ = -(g₁ * g₂) := by
    simp only [u₁, u₂]
    rw [rInner_sub_left, rInner_sub_right, rInner_sub_right, rInner_smul_left, rInner_smul_right,
      rInner_smul_left, rInner_smul_right, hn₁n₂, hzz, rInner_symm z n₂]
    change 0 - g₂ * g₁ - (g₁ * g₂ - g₁ * (g₂ * 1)) = -(g₁ * g₂); ring
  have hIIS_z : rInner II_S z = 0 := by
    simp only [II_S]
    rw [rInner_add_left, rInner_smul_left, rInner_smul_left, hu₁z, hu₂z]
    ring
  have hIIC_z : rInner II_C z = -normSqVec v := by
    simp only [II_C]
    rw [rInner_sub_left, rInner_smul_left, hIIS_z, hzz]
    ring
  have hIIS_u₁ : rInner II_S u₁ = r₁ := by
    simp only [II_S]
    rw [rInner_add_left, rInner_smul_left, rInner_smul_left, hu₁u₁, rInner_symm u₂ u₁, hu₁u₂]
    have hAB : B = A - (g₁ ^ 2 + g₂ ^ 2) := by rw [hg_sq]
    simp only [c₁, c₂, gr]
    field_simp [hA_pos.ne', hB_pos.ne']
    rw [hAB]; ring
  have hIIS_u₂ : rInner II_S u₂ = r₂ := by
    simp only [II_S]
    rw [rInner_add_left, rInner_smul_left, rInner_smul_left, hu₁u₂, hu₂u₂]
    have hAB : B = A - (g₁ ^ 2 + g₂ ^ 2) := by rw [hg_sq]
    simp only [c₁, c₂, gr]
    field_simp [hA_pos.ne', hB_pos.ne']
    rw [hAB]; ring
  have hIIC_n₁ : rInner II_C n₁ = -(hessF z v).re := by
    have hn₁_eq : ∀ j, n₁ j = u₁ j + (g₁ : ℂ) * z j := fun j => by simp [u₁]
    have h1 : rInner II_S n₁ = r₁ := by
      have : rInner II_S n₁ = rInner II_S (fun j => u₁ j + (g₁ : ℂ) * z j) := by
        congr 1; ext j; exact hn₁_eq j
      rw [this, rInner_add_right, rInner_smul_right, hIIS_u₁, hIIS_z]; ring
    simp only [II_C]
    rw [rInner_sub_left, rInner_smul_left, h1, rInner_symm z n₁]
    change r₁ - normSqVec v * g₁ = -(hessF z v).re
    simp only [r₁, q, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hg₁_eq]
    ring
  have hIIC_n₂ : rInner II_C n₂ = -(hessF z v).im := by
    have hn₂_eq : ∀ j, n₂ j = u₂ j + (g₂ : ℂ) * z j := fun j => by simp [u₂]
    have h2 : rInner II_S n₂ = r₂ := by
      have : rInner II_S n₂ = rInner II_S (fun j => u₂ j + (g₂ : ℂ) * z j) := by
        congr 1; ext j; exact hn₂_eq j
      rw [this, rInner_add_right, rInner_smul_right, hIIS_u₂, hIIS_z]; ring
    simp only [II_C]
    rw [rInner_sub_left, rInner_smul_left, h2, rInner_symm z n₂]
    change r₂ - normSqVec v * g₂ = -(hessF z v).im
    simp only [r₂, q, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, hg₂_eq]
    ring
  have hIIS_norm : normSqVec II_S = (r₁ ^ 2 + r₂ ^ 2) / A + gr ^ 2 / (A * B) := by
    rw [← rInner_self]
    have h1 : rInner II_S II_S = c₁ * rInner II_S u₁ + c₂ * rInner II_S u₂ := by
      conv_lhs => rhs; change fun j => (c₁ : ℂ) * u₁ j + (c₂ : ℂ) * u₂ j
      rw [rInner_add_right, rInner_smul_right, rInner_smul_right]
    rw [h1, hIIS_u₁, hIIS_u₂]
    simp only [c₁, c₂, gr]
    field_simp [hA_pos.ne', hB_pos.ne']
    ring
  have h_hess_bound : ‖hessF z v‖ ≤ 6 * normSqVec v := by
    have hzd : ‖z (Fin.last n)‖ ≤ 1 := by
      nlinarith [norm_nonneg (z (Fin.last n))]
    have htri : ‖hessF z v‖ ≤
        (∑ j : Fin n, 2 * ‖v j.castSucc‖ ^ 2) + 6 * ‖z (Fin.last n)‖ * ‖v (Fin.last n)‖ ^ 2 := by
      simp only [hessF]
      calc ‖(∑ j : Fin n, 2 * (v j.castSucc) ^ 2) + 6 * z (Fin.last n) * (v (Fin.last n)) ^ 2‖
          ≤ ‖∑ j : Fin n, 2 * (v j.castSucc) ^ 2‖ + ‖6 * z (Fin.last n) * (v (Fin.last n)) ^ 2‖ :=
            norm_add_le _ _
        _ ≤ (∑ j : Fin n, ‖2 * (v j.castSucc) ^ 2‖) + ‖6 * z (Fin.last n) * (v (Fin.last n)) ^ 2‖ :=
            add_le_add (norm_sum_le _ _) le_rfl
        _ = (∑ j : Fin n, 2 * ‖v j.castSucc‖ ^ 2) + 6 * ‖z (Fin.last n)‖ * ‖v (Fin.last n)‖ ^ 2 := by
            congr 1
            · apply Finset.sum_congr rfl
              intro j _
              simp only [norm_mul, norm_pow, Complex.norm_ofNat]
            · simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have hsumv : normSqVec v = (∑ j : Fin n, ‖v j.castSucc‖ ^ 2) + ‖v (Fin.last n)‖ ^ 2 := by
      rw [normSqVec, Fin.sum_univ_castSucc]
    have hnn1 : 0 ≤ ∑ j : Fin n, ‖v j.castSucc‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hnn2 : 0 ≤ ‖v (Fin.last n)‖ ^ 2 := sq_nonneg _
    have hmul : ∑ j : Fin n, 2 * ‖v j.castSucc‖ ^ 2 = 2 * ∑ j : Fin n, ‖v j.castSucc‖ ^ 2 := by
      rw [Finset.mul_sum]
    have hstep1 : 6 * ‖z (Fin.last n)‖ * ‖v (Fin.last n)‖ ^ 2 ≤ 6 * ‖v (Fin.last n)‖ ^ 2 := by
      have h6 : 6 * ‖z (Fin.last n)‖ ≤ 6 := by linarith only [hzd]
      exact mul_le_mul_of_nonneg_right h6 hnn2
    linarith only [htri, hsumv, hnn1, hmul, hstep1]
  have hq_bound : ‖q‖ ≤ 7 * normSqVec v := by
    have hzd : ‖z (Fin.last n)‖ ≤ 1 := by
      have h1 : ‖z (Fin.last n)‖ ^ 2 ≤ 1 := ht1
      nlinarith only [h1, norm_nonneg (z (Fin.last n))]
    have hzd3 : ‖(z (Fin.last n)) ^ 3‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hzd
    have hnv : 0 ≤ normSqVec v := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have hmul1 : normSqVec v * ‖(z (Fin.last n)) ^ 3‖ ≤ normSqVec v * 1 :=
      mul_le_mul_of_nonneg_left hzd3 hnv
    calc ‖q‖ ≤ ‖-hessF z v‖ + ‖(normSqVec v : ℂ) * (z (Fin.last n)) ^ 3‖ := norm_add_le _ _
      _ = ‖hessF z v‖ + normSqVec v * ‖(z (Fin.last n)) ^ 3‖ := by
          rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnv]
      _ ≤ 6 * normSqVec v + normSqVec v * 1 := by linarith only [h_hess_bound, hmul1]
      _ = 7 * normSqVec v := by ring
  have hr_sq : r₁ ^ 2 + r₂ ^ 2 ≤ 49 * (normSqVec v) ^ 2 := by
    have h1 : r₁ ^ 2 + r₂ ^ 2 = ‖q‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1]
    have hnv : 0 ≤ normSqVec v := Finset.sum_nonneg (fun j _ => sq_nonneg _)
    nlinarith only [hq_bound, norm_nonneg q, hnv]
  have hIIS_le : normSqVec II_S ≤ (441 / 23 : ℝ) * (normSqVec v) ^ 2 := by
    have hcs : gr ^ 2 ≤ (g₁ ^ 2 + g₂ ^ 2) * (r₁ ^ 2 + r₂ ^ 2) := by
      simp only [gr]
      nlinarith only [sq_nonneg (g₁ * r₂ - g₂ * r₁)]
    have h1 : (r₁ ^ 2 + r₂ ^ 2) / A + gr ^ 2 / (A * B) ≤ (r₁ ^ 2 + r₂ ^ 2) / B := by
      have hdiv : gr ^ 2 / (A * B) ≤ ((g₁ ^ 2 + g₂ ^ 2) * (r₁ ^ 2 + r₂ ^ 2)) / (A * B) :=
        div_le_div_of_nonneg_right hcs (mul_pos hA_pos hB_pos).le
      have hAB : B = A - (g₁ ^ 2 + g₂ ^ 2) := by rw [hg_sq]
      have hid : (r₁ ^ 2 + r₂ ^ 2) / A + ((g₁ ^ 2 + g₂ ^ 2) * (r₁ ^ 2 + r₂ ^ 2)) / (A * B) =
          (r₁ ^ 2 + r₂ ^ 2) / B := by
        field_simp [hA_pos.ne', hB_pos.ne']
        rw [hAB]; ring
      linarith only [hdiv, hid]
    have h2 : (r₁ ^ 2 + r₂ ^ 2) / B ≤ (49 * (normSqVec v) ^ 2) / (23 / 9 : ℝ) := by
      have h2a : (r₁ ^ 2 + r₂ ^ 2) / B ≤ (49 * (normSqVec v) ^ 2) / B :=
        div_le_div_of_nonneg_right hr_sq hB_pos.le
      have h2b : (49 * (normSqVec v) ^ 2) / B ≤ (49 * (normSqVec v) ^ 2) / (23 / 9 : ℝ) := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hB_lb
      exact h2a.trans h2b
    rw [hIIS_norm]
    linarith only [h1, h2]
  have hIIC_norm : normSqVec II_C = normSqVec II_S + (normSqVec v) ^ 2 := by
    rw [← rInner_self]
    simp only [II_C]
    rw [rInner_sub_left, rInner_sub_right, rInner_sub_right, rInner_smul_left, rInner_smul_right,
      rInner_smul_left, rInner_smul_right, rInner_self, hIIS_z, rInner_symm z II_S, hIIS_z, hzz]
    ring
  have hIIC_le : normSqVec II_C ≤ (464 / 23 : ℝ) * (normSqVec v) ^ 2 := by
    rw [hIIC_norm]; linarith only [hIIS_le]
  exact ⟨II_S, II_C, ⟨c₁, c₂, fun _ => rfl⟩, fun _ => rfl,
    hIIS_z, hIIC_z, hIIC_n₁, hIIC_n₂, hIIS_le, hIIC_le⟩
