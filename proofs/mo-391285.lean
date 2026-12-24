import OMAStatements.S_mo_391285
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_391285.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m R hR κ
    have e : R - κ • 1 = (hR.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (fun i => hR.eigenvalues i - κ) * star (hR.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := by
      have h1 : Matrix.diagonal (fun i => hR.eigenvalues i - κ) = Matrix.diagonal (RCLike.ofReal ∘ hR.eigenvalues) - κ • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [h1, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, Unitary.mul_star_self_of_mem hR.eigenvectorUnitary.2]
      conv_lhs => rw [hR.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]
    have h2 : (R - κ • 1).PosSemidef ↔ ∀ i, κ ≤ hR.eigenvalues i := by
      have hu : IsUnit (hR.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℝ) := (Unitary.toUnits hR.eigenvectorUnitary).isUnit
      rw [e, Matrix.IsUnit.posSemidef_star_right_conjugate_iff hu, Matrix.posSemidef_diagonal_iff]
      simp only [sub_nonneg]
    have h3 : (R - κ • 1).IsHermitian := hR.sub (Matrix.isHermitian_one.smul (IsSelfAdjoint.all κ))
    have h4 : ∀ v : Fin m → ℝ, star v ⬝ᵥ (R - κ • 1).mulVec v = (∑ i, ∑ j, v i * R i j * v j) - κ * ∑ i, v i ^ 2 := by
      intro v
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, star_trivial]
      simp only [dotProduct, Matrix.mulVec, smul_eq_mul, Finset.mul_sum, pow_two, mul_assoc]
    rw [← h2, Matrix.posSemidef_iff_dotProduct_mulVec]
    simp only [h3, true_and, h4, sub_nonneg]
  · intro n hn κ R
    have hc : (((n - 1 : ℕ)) : ℝ) = (n:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have h3 : ∀ j l, ∑ i : Fin n, R i j i l = (n - 1 : ℝ) * κ * (if j = l then 1 else 0) := by
      intro j l
      have : ∀ i : Fin n, R i j i l = κ * (if j = l then 1 else 0) - (if i = j then (if j = l then κ else 0) else 0) := by
        intro i
        simp only [R]
        by_cases h1 : i = j <;> by_cases h2 : j = l <;> by_cases h3 : i = l <;> simp_all [eq_comm]
      simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, if_true, nsmul_eq_mul]
      split_ifs <;> ring
    refine ⟨fun i j k l => by simp only [R]; ring, fun i j k l => by simp only [R, eq_comm]; ring, h3, ?_, ?_⟩
    · simp only [h3, if_true, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · intro K hK
      have h : ∀ j : Fin n, (n - 1 : ℝ) * κ ≤ ∑ i ∈ Finset.univ.erase j, K i j := by
        intro j
        have := Finset.card_nsmul_le_sum (Finset.univ.erase j) (fun i => K i j) κ (fun i hi => hK i j (Finset.ne_of_mem_erase hi))
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc] at this
        exact this
      refine ⟨h, ?_⟩
      have := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
  · intro n hn
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro H
      have key : ∑ i, ∑ j, (H i j - if i = j then H.trace / n else 0) ^ 2 = (∑ i, ∑ j, H i j ^ 2) - H.trace ^ 2 / n := by
        have : ∀ i j : Fin n, (H i j - if i = j then H.trace / n else 0) ^ 2 = H i j ^ 2 - (if i = j then 2 * H i i * (H.trace / n) - (H.trace / n)^2 else 0) := by
          intro i j
          split_ifs with h
          · subst h; ring
          · ring
        simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have ht : ∑ i, H i i = H.trace := rfl
        rw [← Finset.sum_mul, ← Finset.mul_sum, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
      have nn : 0 ≤ ∑ i, ∑ j, (H i j - if i = j then H.trace / n else 0) ^ 2 :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      refine ⟨by linarith, fun _ => ⟨fun h => ?_, ?_⟩⟩
      · refine ⟨H.trace / n, ?_⟩
        rw [h, sub_self] at key
        ext i j
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _)).1 key i (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).1 h1 j (Finset.mem_univ _)
        have h3 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
        rw [h3]
        simp [Matrix.one_apply]
      · rintro ⟨c, rfl⟩
        simp [Matrix.trace_smul, Matrix.one_apply, ite_pow]
        field_simp
    · intro κ Er Ei lam ns _ h1 h2 h3 h4
      have : (n - 1 : ℝ) * κ * ns ≤ lam * ns := by linarith
      exact le_of_mul_le_mul_right this h4
    · intro κ Ih Iri Ig lam If _ hl hf h1 h2 h3 h4
      subst h1
      have h5 : lam ^ 2 * If / n + (n - 1 : ℝ) * κ * (lam * If) ≤ lam * (lam * If) := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 hn0.le
      have h7 : (n:ℝ) * (lam ^ 2 * If / n + (n - 1 : ℝ) * κ * (lam * If)) = lam * If * (lam + n * (n - 1) * κ) := by
        field_simp
      have h8 : lam + n * (n - 1) * κ ≤ n * lam := by
        have : lam * If * (lam + n * (n - 1) * κ) ≤ lam * If * (n * lam) := by
          rw [← h7]; linarith
        exact le_of_mul_le_mul_left this (mul_pos hl hf)
      have h9 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      have : (n - 1 : ℝ) * (n * κ) ≤ (n - 1) * lam := by linarith
      exact le_of_mul_le_mul_left this (by linarith)
  · intro a ha κ Δ
    have ha' : a ≠ 0 := ha.ne'
    have ibp : ∀ (f : ℝ → ℝ), ContDiff ℝ 2 f →
        (∫ φ in (0 : ℝ)..Real.pi, Δ f φ * f φ * Real.sin φ) =
          κ * ∫ φ in (0 : ℝ)..Real.pi, (deriv f φ) ^ 2 * Real.sin φ := by
      intro f hf
      have hf1 : ContDiff ℝ 1 (deriv f) := by
        have : ContDiff ℝ (1+1) f := by simpa [one_add_one_eq_two] using hf
        exact (contDiff_succ_iff_deriv.1 this).2.2
      have hg : ContDiff ℝ 1 (fun θ => Real.sin θ * deriv f θ) := Real.contDiff_sin.mul hf1
      have hg' := hg.continuous_deriv le_rfl
      have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
      have I := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0:ℝ)) (b := Real.pi)
        (u := f) (v := fun θ => Real.sin θ * deriv f θ) (u' := deriv f) (v' := deriv (fun θ => Real.sin θ * deriv f θ))
        (fun x _ => (hfd x).hasDerivAt) (fun x _ => (hg.differentiable one_ne_zero x).hasDerivAt)
        (hf1.continuous.intervalIntegrable _ _) (hg'.intervalIntegrable _ _)
      simp only [Real.sin_pi, Real.sin_zero, zero_mul, mul_zero, sub_zero, zero_sub] at I
      have e1 : (∫ φ in (0 : ℝ)..Real.pi, Δ f φ * f φ * Real.sin φ) = ∫ φ in (0 : ℝ)..Real.pi, (-κ) * (f φ * deriv (fun θ => Real.sin θ * deriv f θ) φ) := by
        apply intervalIntegral.integral_congr_ae
        have : ∀ᵐ x : ℝ, x ≠ Real.pi := by
          simp [MeasureTheory.ae_iff]
        filter_upwards [this] with x hx hm
        rw [Set.uIoc_of_le Real.pi_pos.le] at hm
        have hs : Real.sin x ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hm.1 (lt_of_le_of_ne hm.2 hx)).ne'
        simp only [Δ, κ]
        field_simp
      rw [e1, intervalIntegral.integral_const_mul, I, neg_mul_neg]
      congr 1
      apply intervalIntegral.integral_congr
      intro x _
      ring
    have hs : ∀ φ ∈ Set.Ioo 0 Real.pi, Real.sin φ ≠ 0 := fun φ h => (Real.sin_pos_of_pos_of_lt_pi h.1 h.2).ne'
    refine ⟨?_, ?_, ?_, ibp, fun f hf => ?_⟩
    · intro φ _
      simp [Δ]
    · intro φ h
      have := hs φ h
      have e : (fun θ => Real.sin θ * deriv Real.cos θ) = fun θ => -(Real.sin θ * Real.sin θ) := by
        funext θ; rw [Real.deriv_cos]; ring
      have d := ((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_sin φ)).neg
      have d' : deriv (fun θ => -(Real.sin θ * Real.sin θ)) φ = _ := d.deriv
      simp only [Δ, κ, e, d']
      field_simp
      ring
    · intro φ h
      have := hs φ h
      have e : (fun θ => Real.sin θ * deriv (fun θ => 3 * (Real.cos θ) ^ 2 - 1) θ) = fun θ => -6 * (Real.cos θ * Real.sin θ ^ 2) := by
        funext θ
        have d : HasDerivAt (fun θ => 3 * (Real.cos θ) ^ 2 - 1) _ θ := (((Real.hasDerivAt_cos θ).pow 2).const_mul 3).sub_const 1
        rw [d.deriv]; push_cast; ring
      have d : HasDerivAt (fun θ => -6 * (Real.cos θ * Real.sin θ ^ 2)) _ φ := ((Real.hasDerivAt_cos φ).mul ((Real.hasDerivAt_sin φ).pow 2)).const_mul (-6)
      simp only [Δ, κ, e, d.deriv]
      field_simp
      push_cast
      simp only [Pi.pow_apply, Real.sin_sq]
      ring
    · rw [ibp f hf]
      refine mul_nonneg (by simp only [κ]; positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun x hx => ?_)
      exact mul_nonneg (sq_nonneg _) (Real.sin_nonneg_of_mem_Icc hx)
