import OMAStatements.S_mo_131165

/-!
# An integral with Gamma functions (Part 2)

Question by curious, https://mathoverflow.net/questions/131165
Original Lean proof by AndrewG179, https://github.com/lefttosolve2/open-math-agents/pull/172997
Copyright 2026 Guillaume Baud and the Left to Solve contributors. Apache-2.0.
Shortened by @science-prince. The square completion, Tonelli argument and choice
of centers follow the original proof. A nearest-center estimate controls all
three singularities and both tails with translates of one integrable function.
-/

open OMA.S_mo_131165 MeasureTheory Set

private lemma schwinger_1d {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    IntegrableOn (fun t : ℝ => Real.exp (-(a * t)) * t ^ (α - 1)) (Ioi 0) ∧
    ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * t ^ (α - 1) = a ^ (-α) * Real.Gamma α := by
  have h : ∫ t in Ioi (0 : ℝ), Real.exp (-(a * t)) * t ^ (α - 1) =
      a ^ (-α) * Real.Gamma α := by
    simp_rw [mul_comm (Real.exp _) (_ ^ (α - 1))]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hα ha, one_div, Real.inv_rpow ha.le,
      Real.rpow_neg ha.le]
  exact ⟨Integrable.of_integral_ne_zero (h.trans_ne (by positivity)), h⟩

private lemma schwinger_prod {n : ℕ} {a α : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hα : ∀ i, 0 < α i) :
    ENNReal.ofReal (∏ i : Fin n, a i ^ (-α i) * Real.Gamma (α i)) =
      ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Ioi (0 : ℝ)),
        ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(a i * t i)) * t i ^ (α i - 1))) := by
  have hmeas : (volume : Measure (Fin n → ℝ)).restrict (Set.univ.pi (fun _ => Ioi (0 : ℝ))) =
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  rw [hmeas]
  have hint : Integrable
      (fun t : Fin n → ℝ => ∏ i : Fin n, (Real.exp (-(a i * t i)) * t i ^ (α i - 1)))
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))) :=
    Integrable.fintype_prod (fun i => (schwinger_1d (ha i) (hα i)).1)
  have hnn : 0 ≤ᵐ[Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))]
      (fun t : Fin n → ℝ => ∏ i : Fin n, (Real.exp (-(a i * t i)) * t i ^ (α i - 1))) := by
    rw [← hmeas]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with t ht
    exact Finset.prod_nonneg fun i _ =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (le_of_lt (ht i (mem_univ i))) _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hprod := integral_fintype_prod_eq_prod
    (μ := fun _ : Fin n => (volume : Measure ℝ).restrict (Ioi (0 : ℝ)))
    (fun i (t : ℝ) => Real.exp (-(a i * t)) * t ^ (α i - 1))
  rw [hprod]
  exact Finset.prod_congr rfl fun i _ => (schwinger_1d (ha i) (hα i)).2.symm

private lemma complete_square_1d {n : ℕ} (t x : Fin n → ℝ) (q : ℝ) (hS : ∑ i, t i ≠ 0) :
    ∑ i : Fin n, t i * (q - x i) ^ 2 =
      (∑ i, t i) * (q - (∑ i, t i)⁻¹ * ∑ i, t i * x i) ^ 2 +
      (∑ i : Fin n, ∑ j : Fin n, t i * t j * (x i - x j) ^ 2) / (2 * ∑ i, t i) := by
  set S := ∑ i : Fin n, t i
  set M := ∑ i : Fin n, t i * x i
  set Q2 := ∑ i : Fin n, t i * (x i) ^ 2
  have hlhs : ∑ i : Fin n, t i * (q - x i) ^ 2 = S * q ^ 2 - 2 * q * M + Q2 := by
    have h1 : ∀ i : Fin n, t i * (q - x i) ^ 2 =
        t i * q ^ 2 - 2 * q * (t i * x i) + t i * (x i) ^ 2 := fun i => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rfl
  have hdbl : ∑ i : Fin n, ∑ j : Fin n, t i * t j * (x i - x j) ^ 2 =
      2 * S * Q2 - 2 * M ^ 2 := by
    have h1 : ∀ i j : Fin n, t i * t j * (x i - x j) ^ 2 =
        (t i * (x i) ^ 2) * t j + t i * (t j * (x j) ^ 2) - 2 * ((t i * x i) * (t j * x j)) :=
      fun i j => by ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    change Q2 * S + S * Q2 - 2 * (M * M) = 2 * S * Q2 - 2 * M ^ 2
    ring
  rw [hlhs, hdbl]
  field_simp [hS]
  ring

private lemma complete_square {d n : ℕ} (t : Fin n → ℝ) (hS : 0 < ∑ i, t i)
    (q : EuclideanSpace ℝ (Fin d)) (k : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin n, t i * ‖q - k i‖ ^ 2 =
      (∑ i, t i) * ‖q - (∑ i, t i)⁻¹ • ∑ i, t i • k i‖ ^ 2 +
      (∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * ∑ i, t i) := by
  have hcoord : ∀ c : Fin d,
      (q - (∑ i, t i)⁻¹ • ∑ i, t i • k i) c =
        q c - (∑ i, t i)⁻¹ * ∑ i, t i * k i c := by
    intro c
    simp [PiLp.sub_apply, PiLp.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hlhs : ∑ i : Fin n, t i * ‖q - k i‖ ^ 2 =
      ∑ c : Fin d, ∑ i : Fin n, t i * (q c - k i c) ^ 2 := by
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have hrhs1 : (∑ i, t i) * ‖q - (∑ i, t i)⁻¹ • ∑ i, t i • k i‖ ^ 2 =
      ∑ c : Fin d, (∑ i, t i) * (q c - (∑ i, t i)⁻¹ * ∑ i, t i * k i c) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hcoord c]
  have hrhs2 : (∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * ∑ i, t i) =
      ∑ c : Fin d, (∑ i : Fin n, ∑ j : Fin n, t i * t j * (k i c - k j c) ^ 2) /
        (2 * ∑ i, t i) := by
    rw [← Finset.sum_div]
    congr 1
    simp_rw [EuclideanSpace.real_norm_sq_eq, PiLp.sub_apply, Finset.mul_sum]
    trans (∑ i : Fin n, ∑ c : Fin d, ∑ j : Fin n, t i * t j * (k i c - k j c) ^ 2)
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hlhs, hrhs1, hrhs2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun c _ => complete_square_1d t (fun i => k i c) (q c) hS.ne'

private lemma gaussian_euclidean {d : ℕ} {S : ℝ} (hS : 0 < S)
    (μ₀ : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ q : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-S * ‖q - μ₀‖ ^ 2)) =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) * S ^ (-(d : ℝ) / 2)) := by
  have hshift :
      ∫⁻ q : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-S * ‖q - μ₀‖ ^ 2)) =
        ∫⁻ q : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (Real.exp (-S * ‖q‖ ^ 2)) := by
    have := lintegral_add_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (fun q : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (Real.exp (-S * ‖q‖ ^ 2))) (-μ₀)
    simpa [sub_eq_add_neg] using this
  rw [hshift]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm
    (V := EuclideanSpace ℝ (Fin d)) hS
  have hi := Integrable.of_integral_ne_zero (h.trans_ne (by positivity))
  have hp : 0 ≤ᵐ[volume] (fun q : EuclideanSpace ℝ (Fin d) => Real.exp (-S * ‖q‖ ^ 2)) :=
    Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp, h, finrank_euclideanSpace_fin,
    Real.div_rpow Real.pi_pos.le hS.le, div_eq_mul_inv, ← Real.rpow_neg hS.le, neg_div]

private lemma multiFactor_schwinger (d n : ℕ) (hd : 0 < d) (hn : 0 < n)
    (ν : Fin n → ℝ) (hν : ∀ i, 0 < ν i) (k : Fin n → EuclideanSpace ℝ (Fin d)) :
    multiFactorIntegral ν k =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2) / ∏ i : Fin n, Real.Gamma (ν i / 2)) *
      ∫⁻ t : Fin n → ℝ in Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)),
        ENNReal.ofReal (
          (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
            (2 * ∑ i : Fin n, t i))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨0, WithLp.toLp 2 (fun _ : Fin d => (1 : ℝ)), ?_⟩
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) => v ⟨0, hd⟩) h
    simp at h0
  set G : ℝ := ∏ i : Fin n, Real.Gamma (ν i / 2)
  have hG_pos : 0 < G := Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (half_pos (hν i))
  set μt : Measure (Fin n → ℝ) := volume.restrict (Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)))
  have hae_ne : ∀ᵐ q : EuclideanSpace ℝ (Fin d) ∂volume, ∀ i : Fin n, q ≠ k i := by
    rw [ae_all_iff]
    intro i
    change volume ({q : EuclideanSpace ℝ (Fin d) | ¬ q ≠ k i}) = 0
    simp only [not_not]
    exact measure_singleton (k i)
  have hmul : ENNReal.ofReal G * multiFactorIntegral ν k =
      ∫⁻ q : EuclideanSpace ℝ (Fin d),
        ∫⁻ t : Fin n → ℝ,
          ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1)))
        ∂μt := by
    rw [multiFactorIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_ne] with q hq
    have ha : ∀ i : Fin n, 0 < ‖q - k i‖ ^ 2 := fun i =>
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hq i)))
    have hα : ∀ i : Fin n, 0 < ν i / 2 := fun i => half_pos (hν i)
    have hsp := schwinger_prod ha hα
    rw [← hsp, ← ENNReal.ofReal_mul hG_pos.le]
    congr 1
    rw [Finset.prod_mul_distrib, mul_comm G]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have hnorm : 0 < ‖q - k i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq i))
    rw [show ‖q - k i‖ ^ 2 = ‖q - k i‖ ^ (2 : ℝ) by norm_cast]
    rw [← Real.rpow_mul hnorm.le]
    congr 1
    ring
  have hmeas_uncurry : Measurable
      (Function.uncurry fun (q : EuclideanSpace ℝ (Fin d)) (t : Fin n → ℝ) =>
        ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1)))) := by
    unfold Function.uncurry
    fun_prop
  rw [lintegral_lintegral_swap hmeas_uncurry.aemeasurable] at hmul
  have hinner :
      (∫⁻ t : Fin n → ℝ,
        (∫⁻ q : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1))))
        ∂μt) =
      ENNReal.ofReal (Real.pi ^ ((d : ℝ) / 2)) *
      ∫⁻ t : Fin n → ℝ,
        ENNReal.ofReal (
          (∏ i : Fin n, t i ^ (ν i / 2 - 1)) *
          (∑ i : Fin n, t i) ^ (-(d : ℝ) / 2) *
          Real.exp (-(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) /
            (2 * ∑ i : Fin n, t i))) ∂μt := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with t ht
    have ht_pos : ∀ i : Fin n, 0 < t i := fun i => ht i (mem_univ i)
    have hS : 0 < ∑ i : Fin n, t i :=
      Finset.sum_pos (fun i _ => ht_pos i) Finset.univ_nonempty
    set S := ∑ i : Fin n, t i
    set μ₀ : EuclideanSpace ℝ (Fin d) := S⁻¹ • ∑ i : Fin n, t i • k i
    set C : ℝ := (∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * S)
    set P : ℝ := ∏ i : Fin n, t i ^ (ν i / 2 - 1)
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ht_pos i).le _
    have hrew : ∀ q : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (∏ i : Fin n, (Real.exp (-(‖q - k i‖ ^ 2 * t i)) * t i ^ (ν i / 2 - 1))) =
          ENNReal.ofReal (P * Real.exp (-C)) *
            ENNReal.ofReal (Real.exp (-S * ‖q - μ₀‖ ^ 2)) := by
      intro q
      rw [← ENNReal.ofReal_mul (mul_nonneg hP_nn (Real.exp_pos _).le)]
      congr 1
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, mul_comm _ P, mul_assoc, ← Real.exp_add]
      congr 2
      have hcs := complete_square t hS q k
      have hsum : ∑ i : Fin n, -(‖q - k i‖ ^ 2 * t i) = -(∑ i : Fin n, t i * ‖q - k i‖ ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hcs]
      ring
    simp_rw [hrew]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, gaussian_euclidean hS μ₀]
    rw [← ENNReal.ofReal_mul (mul_nonneg hP_nn (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
    congr 1
    have hC_neg : -C = -(∑ i : Fin n, ∑ j : Fin n, t i * t j * ‖k i - k j‖ ^ 2) / (2 * S) := by
      simp only [C, neg_div]
    rw [hC_neg]
    ring
  rw [hinner] at hmul
  have hG_ne0 : ENNReal.ofReal G ≠ 0 := (ENNReal.ofReal_pos.mpr hG_pos).ne'
  have hG_neTop : ENNReal.ofReal G ≠ ⊤ := ENNReal.ofReal_ne_top
  apply (ENNReal.mul_right_inj hG_ne0 hG_neTop).mp
  rw [hmul, ENNReal.ofReal_div_of_pos hG_pos, ← mul_assoc,
    ENNReal.mul_div_cancel hG_ne0 hG_neTop]

private lemma threeFactor_symm (d : ℕ) (ν₁ ν₂ ν₃ : ℝ)
    (k₁ k₂ : EuclideanSpace ℝ (Fin d)) :
    threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 =
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-1) (-1) ∧
    threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 (-1) =
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-1) 1 := by
  have hflip : ∀ s₁ s₂ : ℝ,
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ s₁ s₂ =
        threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ (-s₁) (-s₂) := by
    intro s₁ s₂
    unfold threeFactorIntegral
    rw [← lintegral_neg_eq_self]
    congr 1
    ext q
    have h1 : ‖-q + s₁ • k₁‖ = ‖q + (-s₁) • k₁‖ := by
      rw [← norm_neg (-q + s₁ • k₁)]
      congr 1
      simp [neg_smul, add_comm]
    have h2 : ‖-q + s₂ • k₂‖ = ‖q + (-s₂) • k₂‖ := by
      rw [← norm_neg (-q + s₂ • k₂)]
      congr 1
      simp [neg_smul, add_comm]
    rw [norm_neg, h1, h2]
  exact ⟨hflip 1 1, by simpa using hflip 1 (-1)⟩

-- The comparison function behaves like r^(-1/2) at zero and r^(-3/2) at infinity.
private noncomputable def envelope (r : ℝ) := r ^ (-(1 / 2 : ℝ)) * (max (1 / 2) r)⁻¹

private lemma envelope_int : Integrable (fun x : ℝ => envelope |x|) := by
  change Integrable (fun x : ℝ => envelope ‖x‖) volume
  rw [integrable_fun_norm_addHaar (volume : Measure ℝ) (f := envelope)]
  simp only [Module.finrank_self, Nat.sub_self, pow_zero, one_smul]
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 / 2 by norm_num), integrableOn_union]
  constructor
  · have h : IntegrableOn (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) (Ioc 0 (1 / 2)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 / 2) (by norm_num)).1
    exact IntegrableOn.congr_fun (h.const_mul ((1 / 2 : ℝ)⁻¹))
      (fun r hr => by rw [envelope, max_eq_left hr.2, mul_comm]) measurableSet_Ioc
  · have h : IntegrableOn (fun r : ℝ => r ^ (-(3 / 2 : ℝ))) (Ioi (1 / 2)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
    refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
    have hr' : 0 < r := lt_trans (by norm_num) (mem_Ioi.mp hr)
    rw [envelope, max_eq_right (mem_Ioi.mp hr).le, ← Real.rpow_neg_one r, ← Real.rpow_add hr']
    norm_num

-- At a nearest center the two remaining distances are at least max (1/2) a.
private lemma nearest {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c)
    (hs : 1 ≤ a + b) (ht : 1 ≤ a + c) :
    a ^ (-(1 / 2 : ℝ)) * b ^ (-(1 / 2 : ℝ)) * c ^ (-(1 / 2 : ℝ)) ≤ envelope a := by
  let m := max (1 / 2) a
  have hm : 0 < m := lt_max_of_lt_left (by norm_num)
  have h (u : ℝ) (hu : a ≤ u) (hu' : 1 ≤ a + u) :
      u ^ (-(1 / 2 : ℝ)) ≤ m ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hm (max_le (by linarith) hu) (by norm_num)
  rw [mul_assoc, envelope]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ha _)
  refine (mul_le_mul (h b hab hs) (h c hac ht) (Real.rpow_nonneg (ha.trans hac) _)
    (Real.rpow_nonneg hm.le _)).trans_eq ?_
  rw [← Real.rpow_add hm, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]

private lemma integrable_threeFactor_1d :
    Integrable (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
      |x + 2| ^ (-(1 / 2 : ℝ))) volume := by
  have shift (c : ℝ) : Integrable (fun x : ℝ => envelope |x + c|) :=
    (measurePreserving_add_right volume c).integrable_comp_of_integrable envelope_int
  refine ((envelope_int.add (shift 1)).add (shift 2)).mono' (by fun_prop) ?_
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_of_nonneg (show 0 ≤ |x| ^ (-(1 / 2 : ℝ)) *
    |x + 1| ^ (-(1 / 2 : ℝ)) * |x + 2| ^ (-(1 / 2 : ℝ)) by positivity)]
  have h01 : 1 ≤ |x| + |x + 1| := by linarith [neg_le_abs x, le_abs_self (x + 1)]
  have h12 : 1 ≤ |x + 1| + |x + 2| := by linarith [neg_le_abs (x + 1), le_abs_self (x + 2)]
  have h02 : 1 ≤ |x| + |x + 2| := by linarith [neg_le_abs x, le_abs_self (x + 2)]
  have hp (u : ℝ) : 0 ≤ envelope |u| := by unfold envelope; positivity
  by_cases h : |x| ≤ |x + 1|
  · rcases le_total |x| |x + 2| with j | j
    · exact (nearest (abs_nonneg x) h j h01 h02).trans
        ((le_add_of_nonneg_right (hp (x + 1))).trans (le_add_of_nonneg_right (hp (x + 2))))
    · rw [mul_comm, ← mul_assoc]
      exact (nearest (abs_nonneg _) j (j.trans h) (by linarith) (by linarith)).trans
        (le_add_of_nonneg_left (add_nonneg (hp x) (hp (x + 1))))
  · rcases le_total |x + 1| |x + 2| with j | j
    · rw [mul_comm (|x| ^ (-(1 / 2 : ℝ)))]
      exact (nearest (abs_nonneg _) (le_of_not_ge h) j (by linarith) h12).trans
        ((le_add_of_nonneg_left (hp x)).trans (le_add_of_nonneg_right (hp (x + 2))))
    · rw [mul_comm, ← mul_assoc]
      exact (nearest (abs_nonneg _) (j.trans (le_of_not_ge h)) j (by linarith) (by linarith)).trans
        (le_add_of_nonneg_left (add_nonneg (hp x) (hp (x + 1))))

private lemma strict_of_finite {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ENNReal} {c : ENNReal} (hc : c ≠ 0) (hct : c ≠ ⊤)
    (hμ : μ ≠ 0) (hg : AEMeasurable g μ) (hfin : c * (∫⁻ t, g t ∂μ) ≠ ⊤)
    (h : ∀ᵐ t ∂μ, f t < g t) : c * (∫⁻ t, f t ∂μ) < c * (∫⁻ t, g t ∂μ) := by
  have hgt : (∫⁻ t, g t ∂μ) ≠ ⊤ := fun ht => hfin (by rw [ht, ENNReal.mul_top hc])
  exact ENNReal.mul_lt_mul_right hc hct (lintegral_strict_mono hμ hg
    (ne_top_of_le_ne_top hgt (lintegral_mono_ae (h.mono fun _ ht => ht.le))) h)

private lemma threeFactor_asymm :
    ∃ (d : ℕ) (_ : 0 < d) (ν₁ ν₂ ν₃ : ℝ) (_ : 0 < ν₁) (_ : 0 < ν₂) (_ : 0 < ν₃)
      (k₁ k₂ : EuclideanSpace ℝ (Fin d)),
      k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧ k₁ ≠ -k₂ ∧
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 (-1) <
        threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 ∧
      threeFactorIntegral ν₁ ν₂ ν₃ k₁ k₂ 1 1 ≠ ⊤ := by
  let k₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  let k₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ))
  have hfin_p : threeFactorIntegral (1 / 2) (1 / 2) (1 / 2) k₁ k₂ 1 1 ≠ ⊤ := by
    unfold threeFactorIntegral
    have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)
    have hmp2 := volume_preserving_funUnique (Fin 1) ℝ
    have hmp := hmp2.comp hmp1
    have heq :
        (∫⁻ q : EuclideanSpace ℝ (Fin 1),
          ENNReal.ofReal (‖q‖ ^ (-(1 / 2 : ℝ)) * ‖q + (1 : ℝ) • k₁‖ ^ (-(1 / 2 : ℝ)) *
            ‖q + (1 : ℝ) • k₂‖ ^ (-(1 / 2 : ℝ)))) =
        ∫⁻ x : ℝ, ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
          |x + 2| ^ (-(1 / 2 : ℝ))) := by
      have h1 := hmp.lintegral_comp_emb
        ((MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding.comp
          (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding)
        (fun x : ℝ => ENNReal.ofReal (|x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
          |x + 2| ^ (-(1 / 2 : ℝ))))
      rw [← h1]
      congr 1; ext q; congr 1
      have hnorm : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ = |v 0| := by
        intro v
        rw [EuclideanSpace.norm_eq, Finset.univ_unique, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]
        rfl
      simp [hnorm, k₁, k₂]
    rw [heq]
    have hnn : 0 ≤ᵐ[volume] (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * |x + 1| ^ (-(1 / 2 : ℝ)) *
        |x + 2| ^ (-(1 / 2 : ℝ))) :=
      Filter.Eventually.of_forall fun x =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← ofReal_integral_eq_lintegral_ofReal integrable_threeFactor_1d hnn]
    exact ENNReal.ofReal_ne_top
  refine ⟨1, by norm_num, 1 / 2, 1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, k₁, k₂,
    ?_, ?_, ?_, ?_, ?_, hfin_p⟩
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₁] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₂] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₁, k₂] at this
  · intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h; norm_num [k₁, k₂] at this
  · -- Strict inequality I(1, -1) < I(1, 1) via Schwinger parameterization
    let ν : Fin 3 → ℝ := fun _ => 1 / 2
    let kp : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, -k₁, -k₂]
    let km : Fin 3 → EuclideanSpace ℝ (Fin 1) := ![0, -k₁, k₂]
    have hIp : threeFactorIntegral (1 / 2) (1 / 2) (1 / 2) k₁ k₂ 1 1 =
        multiFactorIntegral ν kp := by
      unfold threeFactorIntegral multiFactorIntegral
      congr 1; ext q; congr 1
      rw [Fin.prod_univ_three]
      simp [ν, kp, sub_neg_eq_add]
    have hIm : threeFactorIntegral (1 / 2) (1 / 2) (1 / 2) k₁ k₂ 1 (-1) =
        multiFactorIntegral ν km := by
      unfold threeFactorIntegral multiFactorIntegral
      congr 1; ext q; congr 1
      rw [Fin.prod_univ_three]
      simp [ν, km, sub_eq_add_neg]
    have heq := multiFactor_schwinger 1 3 (by norm_num) (by norm_num) ν (fun _ => by norm_num)
    rw [hIp, heq kp] at hfin_p
    rw [hIp, hIm, heq kp, heq km]
    simp only [Nat.cast_one] at hfin_p ⊢
    set C := Real.pi ^ ((1 : ℝ) / 2) / ∏ i : Fin 3, Real.Gamma (ν i / 2)
    have hC_pos : 0 < C := div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
      (Finset.prod_pos fun i _ => Real.Gamma_pos_of_pos (by norm_num [ν]))
    have hC_ne0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC_pos).ne'
    have hC_neTop : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
    set μt : Measure (Fin 3 → ℝ) := volume.restrict (Set.univ.pi (fun _ => Set.Ioi (0 : ℝ)))
    have hμt_ne0 : μt ≠ 0 := by
      intro h0
      have h1 : μt (Set.univ.pi (fun _ : Fin 3 => Set.Ioo (1 : ℝ) 2)) = 0 := by rw [h0]; simp
      have hsub : Set.univ.pi (fun _ : Fin 3 => Set.Ioo (1 : ℝ) 2) ⊆
          Set.univ.pi (fun _ : Fin 3 => Set.Ioi (0 : ℝ)) := by
        intro t ht i _; exact lt_trans (by norm_num) (ht i (mem_univ i)).1
      rw [Measure.restrict_apply (MeasurableSet.univ_pi fun _ => measurableSet_Ioo),
        inter_eq_left.mpr hsub, Real.volume_pi_Ioo] at h1
      simp at h1
    refine strict_of_finite hC_ne0 hC_neTop hμt_ne0 (by fun_prop) hfin_p ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with t ht
    have ht0 : 0 < t 0 := ht 0 (mem_univ 0)
    have ht1 : 0 < t 1 := ht 1 (mem_univ 1)
    have ht2 : 0 < t 2 := ht 2 (mem_univ 2)
    have hS : 0 < ∑ i : Fin 3, t i := by rw [Fin.sum_univ_three]; linarith
    have hpre_pos : 0 < (∏ i : Fin 3, t i ^ (ν i / 2 - 1)) *
        (∑ i : Fin 3, t i) ^ (-(1 : ℝ) / 2) :=
      mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i (mem_univ i)) _)
        (Real.rpow_pos_of_pos hS _)
    have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin 1), ‖v‖ ^ 2 = (v 0) ^ 2 := by
      intro v; rw [EuclideanSpace.real_norm_sq_eq, Finset.univ_unique, Finset.sum_singleton]; rfl
    have hdbl_lt :
        ∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖kp i - kp j‖ ^ 2 <
        ∑ i : Fin 3, ∑ j : Fin 3, t i * t j * ‖km i - km j‖ ^ 2 := by
      simp [Fin.sum_univ_three, hnorm_sq, kp, km, k₁, k₂]
      nlinarith
    refine (ENNReal.ofReal_lt_ofReal_iff (mul_pos hpre_pos (Real.exp_pos _))).mpr
      (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hpre_pos)
    exact div_lt_div_of_pos_right (neg_lt_neg hdbl_lt) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_131165.main := by
  refine ⟨multiFactor_schwinger, threeFactor_symm, threeFactor_asymm⟩
