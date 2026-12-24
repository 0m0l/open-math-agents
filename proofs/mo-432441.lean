import OMAStatements.S_mo_432441
import Mathlib

open MeasureTheory intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_432441.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn a b hab R hR h_a h_b c_n E B
    have hIcc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab.le
    have int : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc a b) → IntervalIntegrable f volume a b :=
      fun f hf => (hIcc ▸ hf).intervalIntegrable
    constructor
    · intro u ψ hu hψ
      have hw : ContDiff ℝ 1 (deriv u) := by
        have : ContDiff ℝ (1+1) u := by simpa [one_add_one_eq_two] using hu
        exact (contDiff_succ_iff_deriv.mp this).2.2
      have c1 : Continuous (deriv u) := hw.continuous
      have c2 : Continuous (deriv (deriv u)) := hw.continuous_deriv le_rfl
      have c3 : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
      have c4 : Continuous ψ := hψ.continuous
      have c5 : Continuous u := hu.continuous
      have ibp : (∫ x in a..b, (deriv (deriv u) x * ψ x + deriv u x * deriv ψ x))
          = deriv u b * ψ b - deriv u a * ψ a := by
        apply intervalIntegral.integral_deriv_mul_eq_sub
        · intro x _
          exact (hw.differentiable one_ne_zero x).hasDerivAt
        · intro x _
          exact (hψ.differentiable one_ne_zero x).hasDerivAt
        · exact c2.intervalIntegrable _ _
        · exact c3.intervalIntegrable _ _
      have hq : ContinuousOn (fun x => c_n * R x * u x * ψ x) (Set.Icc a b) :=
        ((continuousOn_const.mul hR).mul c5.continuousOn).mul c4.continuousOn
      have e1 : (∫ x in a..b, deriv u x * deriv ψ x + c_n * R x * u x * ψ x)
          = (∫ x in a..b, (-deriv (deriv u) x + c_n * R x * u x) * ψ x)
            + ∫ x in a..b, (deriv (deriv u) x * ψ x + deriv u x * deriv ψ x) := by
        rw [← intervalIntegral.integral_add]
        · congr 1
          funext x
          ring
        · apply int
          exact (c2.neg.continuousOn.add ((continuousOn_const.mul hR).mul c5.continuousOn)).mul c4.continuousOn
        · exact ((c2.mul c4).add (c1.mul c3)).intervalIntegrable _ _
      simp only [B]
      rw [e1, ibp]
      ring
    · intro α hα u ψ hu hψ hpos J Q
      have c4 : Continuous ψ := hψ.continuous
      have c5 : Continuous u := hu.continuous
      have c3 : Continuous (deriv ψ) := hψ.continuous_deriv le_rfl
      have c1 : Continuous (deriv u) := hu.continuous_deriv (by norm_num)
      have hJ : 0 < J u := by
        apply intervalIntegral.intervalIntegral_pos_of_pos_on
        · exact (c5.rpow_const (fun _ => Or.inr (by linarith))).intervalIntegrable _ _
        · intro x hx
          exact Real.rpow_pos_of_pos (hpos x (Set.Ioo_subset_Icc_self hx)) _
        · exact hab
      refine ⟨hJ, ?_⟩
      have hF : ∀ t : ℝ, Continuous (fun x => (u x + t * ψ x) ^ (α+1)) := fun t =>
        (c5.add (continuous_const.mul c4)).rpow_const (fun _ => Or.inr (by linarith))
      have hG : Continuous (fun p : ℝ × ℝ => ψ p.2 * (α+1) * (u p.2 + p.1 * ψ p.2) ^ α) :=
        ((c4.comp continuous_snd).mul continuous_const).mul
          (((c5.comp continuous_snd).add (continuous_fst.mul (c4.comp continuous_snd))).rpow_const
            (fun _ => Or.inr (by linarith)))
      obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hG.continuousOn
      have dJ : HasDerivAt (fun t : ℝ => J (fun x => u x + t * ψ x))
          (∫ x in a..b, ψ x * (α+1) * (u x + 0 * ψ x) ^ α) 0 := by
        refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
          (F := fun t x => (u x + t * ψ x) ^ (α+1))
          (F' := fun t x => ψ x * (α+1) * (u x + t * ψ x) ^ α)
          (bound := fun _ => C) (s := Set.Ioo (-1:ℝ) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
          (Filter.Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
          ((hF 0).intervalIntegrable _ _)
          ((hG.comp (Continuous.prodMk_right (0:ℝ))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x hx t ht => ?_)
          intervalIntegrable_const
          (Filter.Eventually.of_forall fun x _ t _ => ?_)).2
        · rw [Set.uIoc_of_le hab.le] at hx
          exact hC (t, x) ⟨Set.Ioo_subset_Icc_self ht, Set.Ioc_subset_Icc_self hx⟩
        · have h1 : HasDerivAt (fun t : ℝ => u x + t * ψ x) (ψ x) t := by
            simpa using ((hasDerivAt_id t).mul_const (ψ x)).const_add (u x)
          have := h1.rpow_const (p := α+1) (Or.inr (by linarith))
          simpa using this
      have hIu : (∫ x in a..b, ψ x * (α+1) * (u x + 0 * ψ x) ^ α) = (α+1) * ∫ x in a..b, (u x) ^ α * ψ x := by
        rw [← intervalIntegral.integral_const_mul]
        congr 1
        funext x
        simp only [zero_mul, add_zero]
        ring
      rw [hIu] at dJ
      have hEq : ∀ t : ℝ, E (fun x => u x + t * ψ x) = E u + 2 * t * B u ψ + t^2 * E ψ := by
        intro t
        have hd : ∀ x, deriv (fun x => u x + t * ψ x) x = deriv u x + t * deriv ψ x := fun x =>
          ((hu.differentiable (by norm_num) x).hasDerivAt.add
            ((hψ.differentiable one_ne_zero x).hasDerivAt.const_mul t)).deriv
        have i1 : IntervalIntegrable (fun x => deriv u x ^ 2 + c_n * R x * u x ^ 2) volume a b :=
          int _ ((c1.pow 2).continuousOn.add ((continuousOn_const.mul hR).mul (c5.pow 2).continuousOn))
        have i2 : IntervalIntegrable (fun x => deriv u x * deriv ψ x + c_n * R x * u x * ψ x) volume a b :=
          int _ ((c1.mul c3).continuousOn.add (((continuousOn_const.mul hR).mul c5.continuousOn).mul c4.continuousOn))
        have i3 : IntervalIntegrable (fun x => deriv ψ x ^ 2 + c_n * R x * ψ x ^ 2) volume a b :=
          int _ ((c3.pow 2).continuousOn.add ((continuousOn_const.mul hR).mul (c4.pow 2).continuousOn))
        have : (∫ x in a..b, deriv (fun x => u x + t * ψ x) x ^ 2 + c_n * R x * (u x + t * ψ x) ^ 2)
            = (∫ x in a..b, deriv u x ^ 2 + c_n * R x * u x ^ 2)
              + 2 * t * (∫ x in a..b, deriv u x * deriv ψ x + c_n * R x * u x * ψ x)
              + t^2 * ∫ x in a..b, deriv ψ x ^ 2 + c_n * R x * ψ x ^ 2 := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add i1 (i2.const_mul _),
            ← intervalIntegral.integral_add (i1.add (i2.const_mul _)) (i3.const_mul _)]
          congr 1
          funext x
          rw [hd]
          ring
        simp only [E, B]
        rw [this]
        ring
      have dE : HasDerivAt (fun t : ℝ => E (fun x => u x + t * ψ x)) (2 * B u ψ) 0 := by
        rw [funext hEq]
        have := ((((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (B u ψ)).const_add (E u)).add
          ((hasDerivAt_pow 2 (0:ℝ)).mul_const (E ψ))
        simpa [Pi.add_def] using this
      have h0 : (fun x => u x + 0 * ψ x) = u := by funext x; simp
      have hJ0 : J (fun x => u x + 0 * ψ x) = J u := by rw [h0]
      have dP := dJ.rpow_const (p := 2/(α+1)) (Or.inl (by rw [hJ0]; exact hJ.ne'))
      have dQ := dE.div dP (by rw [hJ0]; exact (Real.rpow_pos_of_pos hJ _).ne')
      refine dQ.congr_deriv ?_
      rw [h0]
      simp only [Q]
      have hα1 : α + 1 ≠ 0 := by linarith
      rw [Real.rpow_sub_one hJ.ne', Real.rpow_neg hJ.le]
      have hp : J u ^ (2/(α+1)) ≠ 0 := (Real.rpow_pos_of_pos hJ _).ne'
      have hJne := hJ.ne'
      field_simp
  · intro n hn α hα φ c hc E₀ J₀ Q₀
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hα1 : α + 1 ≠ 0 := by linarith
    have hJnn : ∀ f : (Fin n → ℝ) → ℝ, 0 ≤ J₀ f := fun f =>
      integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg _) _)
    constructor
    · have e1 : E₀ (fun x => c * φ x) = c^2 * E₀ φ := by
        simp only [E₀]
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        funext x
        have : (fun x => c * φ x) = c • φ := rfl
        rw [this, fderiv_const_smul_field, Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have e2 : J₀ (fun x => c * φ x) = |c| ^ (α+1) * J₀ φ := by
        simp only [J₀]
        rw [← MeasureTheory.integral_const_mul]
        congr 1
        funext x
        rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      simp only [Q₀]
      rw [e1, e2, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (hJnn _), ← Real.rpow_mul (abs_nonneg _)]
      have : (α+1) * (2/(α+1)) = (2:ℕ) := by push_cast; field_simp
      rw [this, Real.rpow_natCast, sq_abs]
      have : c^2 ≠ 0 := pow_ne_zero _ hc
      rw [mul_div_mul_left _ _ this]
    · intro lam hl φl
      have cov : ∀ g : (Fin n → ℝ) → ℝ, (∫ x, g (lam • x)) = lam ^ (-(n:ℝ)) * ∫ x, g x := by
        intro g
        rw [MeasureTheory.Measure.integral_comp_smul_of_nonneg volume g lam (hR := hl.le),
          Module.finrank_fin_fun, smul_eq_mul, Real.rpow_neg hl.le, Real.rpow_natCast]
      have e1 : E₀ φl = E₀ φ := by
        have : ∀ x, ‖fderiv ℝ φl x‖ ^ 2 = lam ^ (n:ℝ) * ‖fderiv ℝ φ (lam • x)‖ ^ 2 := by
          intro x
          have h1 : φl = (lam ^ ((n - 2 : ℝ) / 2)) • (fun x => φ (lam • x)) := rfl
          rw [h1, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, norm_smul, norm_smul,
            Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.norm_of_nonneg hl.le, mul_pow, mul_pow,
            ← mul_assoc]
          congr 1
          rw [← mul_pow, ← Real.rpow_add_one hl.ne', ← Real.rpow_natCast, ← Real.rpow_mul hl.le]
          congr 1
          push_cast
          ring
        simp only [E₀]
        simp_rw [this]
        rw [MeasureTheory.integral_const_mul, cov (fun y => ‖fderiv ℝ φ y‖ ^ 2), ← mul_assoc,
          ← Real.rpow_add hl, add_neg_cancel, Real.rpow_zero, one_mul]
      have e2 : J₀ φl = lam ^ ((n - 2 : ℝ) * (α + 1) / 2 - (n : ℝ)) * J₀ φ := by
        have : ∀ x, |φl x| ^ (α+1) = lam ^ ((n - 2 : ℝ) * (α + 1) / 2) * |φ (lam • x)| ^ (α+1) := by
          intro x
          simp only [φl]
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hl.le _),
            Real.mul_rpow (Real.rpow_nonneg hl.le _) (abs_nonneg _), ← Real.rpow_mul hl.le]
          congr 2
          ring
        simp only [J₀]
        simp_rw [this]
        rw [MeasureTheory.integral_const_mul, cov (fun y => |φ y| ^ (α+1)), ← mul_assoc,
          ← Real.rpow_add hl, ← sub_eq_add_neg]
      have e3 : Q₀ φl = lam ^ (2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ)) * Q₀ φ := by
        simp only [Q₀]
        rw [e1, e2, Real.mul_rpow (Real.rpow_nonneg hl.le _) (hJnn _), ← Real.rpow_mul hl.le]
        have : 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) = -(((n - 2 : ℝ) * (α + 1) / 2 - (n : ℝ)) * (2/(α+1))) := by
          field_simp
          ring
        rw [this, Real.rpow_neg hl.le, div_mul_eq_div_div_swap, div_eq_mul_inv, mul_comm]
      have hn2 : (0:ℝ) < n - 2 := by linarith
      have hap : 0 < α + 1 := by linarith
      have key : 2 * (n : ℝ) / (α + 1) - (n - 2 : ℝ) = ((n + 2 : ℝ) / (n - 2 : ℝ) - α) * ((n-2) / (α+1)) := by
        field_simp
        ring
      have hk : (0:ℝ) < (n-2) / (α+1) := div_pos hn2 hap
      refine ⟨e1, e2, e3, ?_, ?_, ?_⟩
      · rw [key, mul_pos_iff_of_pos_right hk, sub_pos]
      · rw [key, mul_eq_zero, or_iff_left hk.ne', sub_eq_zero, eq_comm]
      · rw [key, ← neg_pos, ← neg_mul, mul_pos_iff_of_pos_right hk, neg_sub, sub_pos]
  · intro n hn a b hab R hR hR0 h_a h_b ha hb c_n E
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hc : 0 < c_n := div_pos (by linarith) (by linarith)
    have hk : (0:ℝ) < (n - 2 : ℝ) / 2 := by linarith
    have hnn : ∀ φ : ℝ → ℝ, ∀ x ∈ Set.Icc a b, 0 ≤ deriv φ x ^ 2 + c_n * R x * φ x ^ 2 := fun φ x hx =>
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hc.le (hR0 x hx)) (sq_nonneg _))
    have hI : ∀ φ : ℝ → ℝ, 0 ≤ ∫ x in a..b, deriv φ x ^ 2 + c_n * R x * φ x ^ 2 := fun φ =>
      intervalIntegral.integral_nonneg hab.le (hnn φ)
    have hBd : ∀ φ : ℝ → ℝ, 0 ≤ ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2) := fun φ =>
      mul_nonneg hk.le (add_nonneg (mul_nonneg hb (sq_nonneg _)) (mul_nonneg ha (sq_nonneg _)))
    refine ⟨fun φ _ => add_nonneg (hI φ) (hBd φ), fun hs φ hφ => ?_⟩
    have c3 : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
    have c4 : Continuous φ := hφ.continuous
    constructor
    · intro h0
      have h0' : (∫ x in a..b, deriv φ x ^ 2 + c_n * R x * φ x ^ 2) +
          ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2) = 0 := h0
      have i0 : (∫ x in a..b, deriv φ x ^ 2 + c_n * R x * φ x ^ 2) = 0 := by
        linarith [hI φ, hBd φ]
      have b0 : h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2 = 0 := by
        have : ((n - 2 : ℝ) / 2) * (h_b * (φ b) ^ 2 + h_a * (φ a) ^ 2) = 0 := by linarith [hI φ, hBd φ]
        exact (mul_eq_zero.mp this).resolve_left hk.ne'
      have z : ∀ x ∈ Set.Icc a b, deriv φ x ^ 2 + c_n * R x * φ x ^ 2 = 0 := by
        intro x hx
        by_contra hne
        have := intervalIntegral.integral_pos (f := fun x => deriv φ x ^ 2 + c_n * R x * φ x ^ 2) hab
          ((c3.pow 2).continuousOn.add ((continuousOn_const.mul hR).mul (c4.pow 2).continuousOn))
          (fun y hy => hnn φ y (Set.Ioc_subset_Icc_self hy))
          ⟨x, hx, lt_of_le_of_ne (hnn φ x hx) (Ne.symm hne)⟩
        linarith
      have d0 : ∀ x ∈ Set.Icc a b, deriv φ x = 0 := by
        intro x hx
        have h1 := z x hx
        have h2 : 0 ≤ c_n * R x * φ x ^ 2 := mul_nonneg (mul_nonneg hc.le (hR0 x hx)) (sq_nonneg _)
        have : deriv φ x ^ 2 = 0 := by nlinarith [sq_nonneg (deriv φ x)]
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      have const : ∀ x ∈ Set.Icc a b, φ x = φ a := by
        apply constant_of_has_deriv_right_zero c4.continuousOn
        intro x hx
        have := (hφ.differentiable one_ne_zero x).hasDerivAt
        rw [d0 x (Set.Ico_subset_Icc_self hx)] at this
        exact this.hasDerivWithinAt
      have pa : φ a = 0 := by
        have t1 := mul_nonneg hb (sq_nonneg (φ b))
        have t2 := mul_nonneg ha (sq_nonneg (φ a))
        rcases hs with h | h | ⟨x, hx, h⟩
        · have : h_a * (φ a)^2 = 0 := by linarith
          exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left h.ne')
        · have : h_b * (φ b)^2 = 0 := by linarith
          have := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left h.ne')
          rw [const b (Set.right_mem_Icc.mpr hab.le)] at this
          exact this
        · have h1 := z x hx
          rw [d0 x hx] at h1
          have : c_n * R x * φ x ^ 2 = 0 := by simpa using h1
          have := pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left (mul_pos hc h).ne')
          rw [const x hx] at this
          exact this
      intro x hx
      rw [const x hx, pa]
    · intro h0
      have pa := h0 a (Set.left_mem_Icc.mpr hab.le)
      have pb := h0 b (Set.right_mem_Icc.mpr hab.le)
      have i0 : (∫ x in a..b, deriv φ x ^ 2 + c_n * R x * φ x ^ 2) = 0 := by
        apply intervalIntegral.integral_zero_ae
        have : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [this] with x hxb hx
        rw [Set.uIoc_of_le hab.le] at hx
        have hx' : x ∈ Set.Ioo a b := ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
        have : φ =ᶠ[nhds x] (fun _ => 0) := by
          filter_upwards [Ioo_mem_nhds hx'.1 hx'.2] with y hy
          exact h0 y (Set.Ioo_subset_Icc_self hy)
        rw [this.deriv_eq, h0 x (Set.Ioo_subset_Icc_self hx')]
        simp
      simp only [E]
      rw [i0, pa, pb]
      ring
  · intro n hn L h hL hh
    have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
    set k : ℝ := ((n - 2 : ℝ) / 2) * h with hkdef
    have hk : 0 < k := mul_pos (by linarith) hh
    have hπ := Real.pi_pos
    have hML : Real.pi / (2 * L) * L = Real.pi / 2 := by field_simp
    have hrange : ∀ μ ∈ Set.Ioo 0 (Real.pi / (2 * L)), μ * L ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) ∧ 0 < μ * L := by
      intro μ hμ
      have h1 : μ * L < Real.pi / 2 := hML ▸ mul_lt_mul_of_pos_right hμ.2 hL
      have h2 := mul_pos hμ.1 hL
      exact ⟨⟨by linarith, h1⟩, h2⟩
    have hex : ∃ μ ∈ Set.Ioo 0 (Real.pi / (2 * L)), μ * Real.tan (μ * L) = k := by
      have hM : 0 < Real.pi / (2 * L) := by positivity
      have := intermediate_value_Ioo (f := fun μ => μ * Real.sin (μ * L) - k * Real.cos (μ * L)) hM.le
        (by fun_prop)
      have h0 : (0:ℝ) ∈ Set.Ioo ((fun μ => μ * Real.sin (μ * L) - k * Real.cos (μ * L)) 0)
          ((fun μ => μ * Real.sin (μ * L) - k * Real.cos (μ * L)) (Real.pi / (2 * L))) := by
        simp only [hML, Real.sin_pi_div_two, Real.cos_pi_div_two]
        constructor
        · simpa using hk
        · simpa using hM
      obtain ⟨μ, hμ, he⟩ := this h0
      refine ⟨μ, hμ, ?_⟩
      have hcos : 0 < Real.cos (μ * L) := Real.cos_pos_of_mem_Ioo (hrange μ hμ).1
      rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff hcos.ne']
      simp only at he
      linarith
    obtain ⟨μ, hμ, he⟩ := hex
    have hcos : 0 < Real.cos (μ * L) := Real.cos_pos_of_mem_Ioo (hrange μ hμ).1
    have hpos : ∀ x ∈ Set.Icc (-L) L, 0 < Real.cos (μ * x) := by
      intro x hx
      apply Real.cos_pos_of_mem_Ioo
      have h1 := (hrange μ hμ).1.2
      have h2 : μ * x ≤ μ * L := mul_le_mul_of_nonneg_left hx.2 hμ.1.le
      have h3 : μ * (-L) ≤ μ * x := mul_le_mul_of_nonneg_left hx.1 hμ.1.le
      exact ⟨by linarith, by linarith⟩
    have d1 : ∀ x, HasDerivAt (fun x => Real.cos (μ * x)) (-Real.sin (μ * x) * μ) x := fun x => by
      simpa using ((hasDerivAt_id x).const_mul μ).cos
    have e1 : deriv (fun x => Real.cos (μ * x)) = fun x => -Real.sin (μ * x) * μ :=
      funext fun x => (d1 x).deriv
    have d2 : ∀ x, HasDerivAt (fun x => -Real.sin (μ * x) * μ) (-(Real.cos (μ * x) * μ) * μ) x := fun x => by
      have := (((hasDerivAt_id x).const_mul μ).sin.neg).mul_const μ
      simpa [Pi.neg_def] using this
    have hbc : Real.sin (μ * L) * μ = k * Real.cos (μ * L) := by
      rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff hcos.ne'] at he
      linarith
    refine ⟨μ, ⟨hμ, he, hpos, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro x
      rw [e1, (d2 x).deriv]
      ring
    · rw [e1]
      simp only []
      linear_combination -hbc
    · rw [e1]
      simp only [mul_neg, Real.sin_neg, Real.cos_neg, neg_neg]
      linear_combination -hbc
    · have hI : 0 < ∫ x in (-L)..L, Real.cos (μ * x) ^ 2 := by
        apply intervalIntegral.intervalIntegral_pos_of_pos_on
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · intro x hx
          exact pow_pos (hpos x (Set.Ioo_subset_Icc_self hx)) 2
        · linarith
      rw [e1, div_eq_iff hI.ne']
      have ibp : (∫ x in (-L)..L, ((-(Real.cos (μ * x) * μ) * μ) * Real.cos (μ * x)
            + (-Real.sin (μ * x) * μ) * (-Real.sin (μ * x) * μ)))
          = (-Real.sin (μ * L) * μ) * Real.cos (μ * L) - (-Real.sin (μ * (-L)) * μ) * Real.cos (μ * (-L)) := by
        apply intervalIntegral.integral_deriv_mul_eq_sub (u := fun x => -Real.sin (μ * x) * μ)
          (v := fun x => Real.cos (μ * x))
        · intro x _; exact d2 x
        · intro x _; exact d1 x
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      have split : (∫ x in (-L)..L, (-Real.sin (μ * x) * μ) ^ 2)
          = (∫ x in (-L)..L, ((-(Real.cos (μ * x) * μ) * μ) * Real.cos (μ * x)
            + (-Real.sin (μ * x) * μ) * (-Real.sin (μ * x) * μ)))
            + μ^2 * ∫ x in (-L)..L, Real.cos (μ * x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
        · congr 1
          funext x
          ring
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
        · exact Continuous.intervalIntegrable (by fun_prop) _ _
      rw [split, ibp]
      simp only [mul_neg, Real.sin_neg, Real.cos_neg, neg_neg]
      rw [hkdef] at hbc
      linear_combination (-2 * Real.cos (μ * L)) * hbc
    · exact pow_lt_pow_left₀ hμ.2 hμ.1.le two_ne_zero
    · rintro ν ⟨hν, hνe, -⟩
      have mono : ∀ x ∈ Set.Ioo 0 (Real.pi / (2 * L)), ∀ y ∈ Set.Ioo 0 (Real.pi / (2 * L)), x < y →
          x * Real.tan (x * L) < y * Real.tan (y * L) := by
        intro x hx y hy hxy
        have h1 := hrange x hx
        have h2 := hrange y hy
        have ht := Real.strictMonoOn_tan h1.1 h2.1 (mul_lt_mul_of_pos_right hxy hL)
        have t0 := Real.tan_pos_of_pos_of_lt_pi_div_two h1.2 h1.1.2
        exact mul_lt_mul'' hxy ht hx.1.le t0.le
      rcases lt_trichotomy ν μ with c | c | c
      · have := mono ν hν μ hμ c
        rw [hνe, he] at this
        exact absurd this (lt_irrefl _)
      · exact c
      · have := mono μ hμ ν hν c
        rw [hνe, he] at this
        exact absurd this (lt_irrefl _)
