import OMAStatements.S_mo_368471
import Mathlib

open OMA.S_mo_368471

/-- Pointwise formula for the operator of `[[1,1],[0,0]]`. -/
theorem mo368471_mopA_apply (p : ENNReal) [Fact (1 ≤ p)] (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    mop p !![1, 1; 0, 0] x = WithLp.toLp p ![x 0 + x 1, 0] := by
  apply WithLp.ofLp_injective p
  funext i
  fin_cases i <;> simp [mop, dotProduct, Fin.sum_univ_two]

/-- Pointwise formula for the operator of the transpose `[[1,0],[1,0]]`. -/
theorem mo368471_mopAT_apply (p : ENNReal) [Fact (1 ≤ p)] (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    mop p (Matrix.transpose !![1, 1; 0, 0]) x = WithLp.toLp p ![x 0, x 0] := by
  apply WithLp.ofLp_injective p
  funext i
  fin_cases i <;> simp [mop]

/-- The `l^p` norm of a vector of `Fin 2 → ℝ`. -/
theorem mo368471_norm_toLp (p : ENNReal) [Fact (1 ≤ p)] (hr : 0 < p.toReal) (a b : ℝ) :
    ‖(WithLp.toLp p ![a, b] : PiLp p (fun _ : Fin 2 => ℝ))‖
      = (|a| ^ p.toReal + |b| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hr]
  simp [Fin.sum_univ_two]

/-- The `l^p` norm of an element of `l^p(Fin 2)`. -/
theorem mo368471_norm_eq (p : ENNReal) [Fact (1 ≤ p)] (hr : 0 < p.toReal)
    (x : PiLp p (fun _ : Fin 2 => ℝ)) :
    ‖x‖ = (|x 0| ^ p.toReal + |x 1| ^ p.toReal) ^ (1 / p.toReal) := by
  rw [PiLp.norm_eq_sum hr]
  simp [Fin.sum_univ_two]

/-- Two-term power mean inequality over the reals. -/
theorem mo368471_pow_mean (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  lift a to NNReal using ha
  lift b to NNReal using hb
  exact_mod_cast NNReal.rpow_add_le_mul_rpow_add_rpow a b hr

/-- Upper bound for the operator norm of `[[1,1],[0,0]]` on `l^p`. -/
theorem mo368471_normA_le (p : ENNReal) [Fact (1 ≤ p)] (hr : 1 ≤ p.toReal) :
    ‖mop p !![1, 1; 0, 0]‖ ≤ 2 ^ (1 - 1 / p.toReal) := by
  have hr0 : 0 < p.toReal := lt_of_lt_of_le one_pos hr
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [mo368471_mopA_apply, mo368471_norm_toLp p hr0, mo368471_norm_eq p hr0 x]
  have h0 : |(0 : ℝ)| ^ p.toReal = 0 := by
    rw [abs_zero, Real.zero_rpow hr0.ne']
  rw [h0, add_zero]
  have hS : 0 ≤ |x 0| ^ p.toReal + |x 1| ^ p.toReal := by positivity
  have h1 : |x 0 + x 1| ^ p.toReal
      ≤ 2 ^ (p.toReal - 1) * (|x 0| ^ p.toReal + |x 1| ^ p.toReal) :=
    le_trans (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hr0.le)
      (mo368471_pow_mean _ _ _ (abs_nonneg _) (abs_nonneg _) hr)
  calc (|x 0 + x 1| ^ p.toReal) ^ (1 / p.toReal)
      ≤ (2 ^ (p.toReal - 1) * (|x 0| ^ p.toReal + |x 1| ^ p.toReal)) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)
    _ = (2 ^ (p.toReal - 1)) ^ (1 / p.toReal)
          * (|x 0| ^ p.toReal + |x 1| ^ p.toReal) ^ (1 / p.toReal) :=
        Real.mul_rpow (by positivity) hS
    _ = 2 ^ (1 - 1 / p.toReal) * (|x 0| ^ p.toReal + |x 1| ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 2
        field_simp

/-- Upper bound for the operator norm of the transpose `[[1,0],[1,0]]` on `l^p`. -/
theorem mo368471_normAT_le (p : ENNReal) [Fact (1 ≤ p)] (hr : 1 ≤ p.toReal) :
    ‖mop p (Matrix.transpose !![1, 1; 0, 0])‖ ≤ 2 ^ (1 / p.toReal) := by
  have hr0 : 0 < p.toReal := lt_of_lt_of_le one_pos hr
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [mo368471_mopAT_apply, mo368471_norm_toLp p hr0]
  have hx : |x 0| ≤ ‖x‖ := by
    have h := PiLp.norm_apply_le x 0
    rwa [Real.norm_eq_abs] at h
  have h2 : |x 0| ^ p.toReal + |x 0| ^ p.toReal = 2 * |x 0| ^ p.toReal := by ring
  have h3 : (|x 0| ^ p.toReal) ^ (1 / p.toReal) = |x 0| := by
    rw [one_div, Real.rpow_rpow_inv (abs_nonneg _) hr0.ne']
  rw [h2, Real.mul_rpow (by norm_num) (by positivity), h3]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

/-- `2` is an eigenvalue of the product operator, with eigenvector `(1,1)`. -/
theorem mo368471_two_mem_spectrum (p : ENNReal) [Fact (1 ≤ p)] :
    (2 : ℝ) ∈ spectrum ℝ
      (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0]) := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hTv : (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0])
      (WithLp.toLp p ![1, 1]) = (2 : ℝ) • (WithLp.toLp p ![1, 1]) := by
    have hmul : (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0])
        (WithLp.toLp p ![1, 1])
        = mop p (Matrix.transpose !![1, 1; 0, 0]) (mop p !![1, 1; 0, 0] (WithLp.toLp p ![1, 1])) :=
      rfl
    rw [hmul, mo368471_mopA_apply, mo368471_mopAT_apply]
    apply WithLp.ofLp_injective p
    funext i
    fin_cases i <;> simp <;> norm_num
  have h0 : (u : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ))
      (WithLp.toLp p ![1, 1]) = 0 := by
    rw [hu]
    have hsub : (algebraMap ℝ (PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ)) 2
        - mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0]) (WithLp.toLp p ![1, 1])
        = (2 : ℝ) • (WithLp.toLp p ![1, 1])
          - (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0])
              (WithLp.toLp p ![1, 1]) := rfl
    rw [hsub, hTv, sub_self]
  have h1 : (WithLp.toLp p ![1, 1] : PiLp p (fun _ : Fin 2 => ℝ)) = 0 := by
    have h : ((↑u⁻¹ : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ))
        * (↑u : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ)))
        (WithLp.toLp p ![1, 1]) = WithLp.toLp p ![1, 1] := by
      rw [Units.inv_mul]; rfl
    have h' : ((↑u⁻¹ : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ))
        * (↑u : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ)))
        (WithLp.toLp p ![1, 1])
        = (↑u⁻¹ : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ))
            ((↑u : PiLp p (fun _ : Fin 2 => ℝ) →L[ℝ] PiLp p (fun _ : Fin 2 => ℝ))
              (WithLp.toLp p ![1, 1])) := rfl
    rw [h', h0, map_zero] at h
    exact h.symm
  have h2 : (WithLp.toLp p ![1, 1] : PiLp p (fun _ : Fin 2 => ℝ)) 0 = 0 := by
    rw [h1]; rfl
  have h3 : (WithLp.toLp p ![1, 1] : PiLp p (fun _ : Fin 2 => ℝ)) 0 = (1 : ℝ) := rfl
  rw [h3] at h2
  exact one_ne_zero h2

/-- Core computation: spectral radius `2`, product of norms `2`, and the exact norm of `A`. -/
theorem mo368471_core (p : ENNReal) [Fact (1 ≤ p)] (hr1 : 1 < p.toReal) :
    spectralRadius ℝ (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0]) = 2 ∧
    ‖mop p !![1, 1; 0, 0]‖ * ‖mop p (Matrix.transpose !![1, 1; 0, 0])‖ = 2 ∧
    ‖mop p !![1, 1; 0, 0]‖ = 2 ^ (1 - 1 / p.toReal) := by
  have ha_le : ‖mop p !![1, 1; 0, 0]‖ ≤ 2 ^ (1 - 1 / p.toReal) := mo368471_normA_le p hr1.le
  have hb_le : ‖mop p (Matrix.transpose !![1, 1; 0, 0])‖ ≤ 2 ^ (1 / p.toReal) :=
    mo368471_normAT_le p hr1.le
  have ha0 : 0 ≤ ‖mop p !![1, 1; 0, 0]‖ := norm_nonneg _
  have hmem := mo368471_two_mem_spectrum p
  have hmul : ‖mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0]‖
      ≤ ‖mop p (Matrix.transpose !![1, 1; 0, 0])‖ * ‖mop p !![1, 1; 0, 0]‖ := norm_mul_le _ _
  have hsr := spectrum.spectralRadius_le_nnnorm (𝕜 := ℝ)
    (mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0])
  generalize mop p (Matrix.transpose !![1, 1; 0, 0]) * mop p !![1, 1; 0, 0] = T at hmem hmul hsr ⊢
  generalize ‖mop p !![1, 1; 0, 0]‖ = a at ha_le ha0 hmul ⊢
  generalize ‖mop p (Matrix.transpose !![1, 1; 0, 0])‖ = b at hb_le hmul ⊢
  have hprod : (2 : ℝ) ^ (1 - 1 / p.toReal) * 2 ^ (1 / p.toReal) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h : 1 - 1 / p.toReal + 1 / p.toReal = 1 := by ring
    rw [h, Real.rpow_one]
  have hB0 : (0 : ℝ) < 2 ^ (1 / p.toReal) := by positivity
  have h2' : ENNReal.ofReal (2 : ℝ) = 2 := by simp
  have hlow : (2 : ENNReal) ≤ spectralRadius ℝ T := by
    have h : ((‖(2 : ℝ)‖₊ : NNReal) : ENNReal) ≤ spectralRadius ℝ T :=
      le_iSup₂ (f := fun (k : ℝ) (_ : k ∈ spectrum ℝ T) => ((‖k‖₊ : NNReal) : ENNReal)) 2 hmem
    have h2 : ((‖(2 : ℝ)‖₊ : NNReal) : ENNReal) = 2 := by
      rw [← enorm_eq_nnnorm, ← ofReal_norm, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact h2'
    rwa [h2] at h
  have hup : spectralRadius ℝ T ≤ ENNReal.ofReal ‖T‖ := by
    calc spectralRadius ℝ T ≤ ((‖T‖₊ : NNReal) : ENNReal) := hsr
      _ = ENNReal.ofReal ‖T‖ := ((ofReal_norm T).trans (enorm_eq_nnnorm T)).symm
  have hT2 : (2 : ℝ) ≤ ‖T‖ := by
    have h : ENNReal.ofReal 2 ≤ ENNReal.ofReal ‖T‖ := by
      rw [h2']
      exact hlow.trans hup
    exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg T)).mp h
  have hba_le : b * a ≤ 2 := by
    calc b * a ≤ 2 ^ (1 / p.toReal) * 2 ^ (1 - 1 / p.toReal) :=
          mul_le_mul hb_le ha_le ha0 hB0.le
      _ = 2 := by rw [mul_comm]; exact hprod
  have hba : b * a = 2 := le_antisymm hba_le (hT2.trans hmul)
  have hTn : ‖T‖ = 2 := le_antisymm (hmul.trans hba_le) hT2
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm _ hlow
    calc spectralRadius ℝ T ≤ ENNReal.ofReal ‖T‖ := hup
      _ = 2 := by rw [hTn]; exact h2'
  · rw [mul_comm]; exact hba
  · apply le_antisymm ha_le
    by_contra hnot
    have hlt : a < 2 ^ (1 - 1 / p.toReal) := lt_of_le_of_ne ha_le (fun he => hnot (le_of_eq he.symm))
    have h : b * a < 2 := by
      calc b * a ≤ 2 ^ (1 / p.toReal) * a := mul_le_mul_of_nonneg_right hb_le ha0
        _ < 2 ^ (1 / p.toReal) * 2 ^ (1 - 1 / p.toReal) := mul_lt_mul_of_pos_left hlt hB0
        _ = 2 := by rw [mul_comm]; exact hprod
    exact absurd hba h.ne

theorem OMA.solution : type_of% @OMA.S_mo_368471.main := by
  intro p inst hp1 hptop hp2
  have hr1 : 1 < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
    rwa [ENNReal.toReal_one] at h
  have hr0 : 0 < p.toReal := lt_trans one_pos hr1
  obtain ⟨hrad, hab, ha⟩ := mo368471_core p hr1
  refine ⟨?_, ?_⟩
  · rw [hrad, hab]
    simp
  · rw [hrad]
    intro h
    have ha2 : ‖mop p !![1, 1; 0, 0]‖ ^ 2 = 2 := by
      have h2 : ENNReal.ofReal (‖mop p !![1, 1; 0, 0]‖ ^ 2) = ENNReal.ofReal 2 := by
        rw [← h]
        simp
      exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by norm_num)).mp h2
    have h4 : (2 : ℝ) ^ ((1 - 1 / p.toReal) * 2) = 2 ^ (1 : ℝ) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← ha, Real.rpow_two, Real.rpow_one]
      exact ha2
    have h5 : (1 - 1 / p.toReal) * 2 = 1 :=
      (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)).mp h4
    have hne : p.toReal ≠ 0 := hr0.ne'
    have h6 : p.toReal = 2 := by
      field_simp at h5
      linarith
    apply hp2
    calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hptop).symm
      _ = ENNReal.ofReal 2 := by rw [h6]
      _ = 2 := by simp

