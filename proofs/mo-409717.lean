import OMAStatements.S_mo_409717

open Set Filter Topology MvPolynomial

namespace OMA.S_mo_409717_Proof

private lemma irreducible_X0 : Irreducible (X 0 : MvPolynomial (Fin 2) ℂ) := by
  have hirr : Irreducible (Polynomial.X : Polynomial (MvPolynomial (Fin 1) ℂ)) :=
    Polynomial.irreducible_X
  have heq : (finSuccEquiv ℂ 1).toMulEquiv (X 0) = Polynomial.X := by
    simp [finSuccEquiv_X_zero]
  rw [← heq] at hirr
  exact (MulEquiv.irreducible_iff _).mp hirr

private lemma exists_nat_eval_ne_zero (b : MvPolynomial (Fin 2) ℂ)
    (hx : ∃ x : Fin 2 → ℂ, MvPolynomial.eval x (X 0) = 0 ∧ x ∈ OMA.S_mo_409717.offZero b)
    (g : ℕ → ℂ) (hg : Function.Injective g) :
    ∃ m : ℕ, MvPolynomial.eval ![0, g m] b ≠ 0 := by
  obtain ⟨x, hx0, hxb⟩ := hx
  simp only [eval_X] at hx0
  let p : Polynomial ℂ := MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X] b
  have hp_eval : ∀ w : ℂ, Polynomial.eval w p = MvPolynomial.eval ![0, w] b := by
    intro w
    change ((Polynomial.evalRingHom w).comp
        (MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X])) b =
      MvPolynomial.eval ![0, w] b
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp
  have hp_ne : p ≠ 0 := by
    intro h0
    have hxeq : x = ![0, x 1] := by
      ext i; fin_cases i <;> simp [hx0]
    have : MvPolynomial.eval x b = 0 := by
      rw [hxeq, ← hp_eval (x 1), h0, Polynomial.eval_zero]
    exact hxb this
  have hfin : (p.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hinf : (Set.range g).Infinite := Set.infinite_range_of_injective hg
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (hinf.diff hfin).nonempty
  refine ⟨m, ?_⟩
  rw [← hp_eval (g m)]
  intro hroot
  apply hm
  simp [hp_ne, hroot]

end OMA.S_mo_409717_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409717.main) := by
  intro H
  let g : MvPolynomial (Fin 2) ℂ := X 0
  let h : MvPolynomial (Fin 2) ℂ := X 0
  let f : (Fin 2 → ℂ) → ℂ := fun x =>
    Complex.sin ((Real.pi : ℂ) * x 1) * Complex.exp (1 / x 0)
  have hg_ne : g ≠ 0 := X_ne_zero 0
  have hh_irr : Irreducible h := OMA.S_mo_409717_Proof.irreducible_X0
  have hhg : h ∣ g := dvd_refl _
  have hf_analytic : AnalyticOnNhd ℂ f (OMA.S_mo_409717.offZero g) := by
    intro x hx
    have hx0 : x 0 ≠ 0 := by simpa [OMA.S_mo_409717.offZero, g] using hx
    have ha0 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 0) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt x
    have ha1 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 1) x :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt x
    have hsin : AnalyticAt ℂ (fun y : Fin 2 → ℂ => Complex.sin ((Real.pi : ℂ) * y 1)) x :=
      (Complex.differentiable_sin.analyticAt _).comp (analyticAt_const.mul ha1)
    have hexp : AnalyticAt ℂ (fun y : Fin 2 → ℂ => Complex.exp (1 / y 0)) x := by
      have hinv : AnalyticAt ℂ (fun y : Fin 2 → ℂ => 1 / y 0) x := by
        simp only [one_div]
        exact ha0.inv hx0
      exact (Complex.differentiable_exp.analyticAt _).comp hinv
    exact hsin.mul hexp
  have hnot_ext : ¬ ∃ k : ℕ, OMA.S_mo_409717.generalOn h (OMA.S_mo_409717.extendsNear g h f k) := by
    rintro ⟨k, b, hb_ex, hb_all⟩
    have hinj : Function.Injective (fun m : ℕ => (m : ℂ) + 1 / 2) := by
      intro m n hmn
      exact Nat.cast_injective (add_right_cancel hmn)
    obtain ⟨m, hm⟩ := OMA.S_mo_409717_Proof.exists_nat_eval_ne_zero b hb_ex _ hinj
    let x0 : Fin 2 → ℂ := ![0, (m : ℂ) + 1 / 2]
    have hx0_h : MvPolynomial.eval x0 h = 0 := by simp [h, x0]
    have hx0_b : x0 ∈ OMA.S_mo_409717.offZero b := hm
    obtain ⟨F, hF_an, hF_eq⟩ := hb_all x0 hx0_h hx0_b
    let seq : ℝ → Fin 2 → ℂ := fun R => ![(R : ℂ)⁻¹, (m : ℂ) + 1 / 2]
    have hseq_nhds : Tendsto seq atTop (𝓝 x0) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simp only [seq, x0, Matrix.cons_val_zero]
        have h0 : Tendsto (fun R : ℝ => ((R⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) :=
          (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero : _)
        simpa [Complex.ofReal_inv] using h0
      · simp only [seq, x0, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact tendsto_const_nhds
    have hseq_within : Tendsto seq atTop (𝓝[OMA.S_mo_409717.offZero g] x0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hseq_nhds, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      change MvPolynomial.eval (seq R) (X 0) ≠ 0
      simp [seq, hR.ne']
    have hev_eq : ∀ᶠ R : ℝ in atTop,
        Real.exp R / R ^ k = ‖F (seq R)‖ := by
      filter_upwards [hF_eq.filter_mono hseq_within, eventually_gt_atTop (0 : ℝ)] with R hR_eq hR_pos
      have h1 : MvPolynomial.eval (seq R) h = (R : ℂ)⁻¹ := by simp [h, seq]
      have h2 : f (seq R) = (-1 : ℂ) ^ m * Complex.exp (R : ℂ) := by
        simp only [f, seq, Matrix.cons_val_one, Matrix.cons_val_zero, one_div, inv_inv]
        have hsin : Complex.sin ((Real.pi : ℂ) * ((m : ℂ) + 2⁻¹)) = (-1 : ℂ) ^ m := by
          rw [show (Real.pi : ℂ) * ((m : ℂ) + 2⁻¹) = ((Real.pi * ((m : ℝ) + 2⁻¹) : ℝ) : ℂ) by
              push_cast; ring,
            ← Complex.ofReal_sin,
            show Real.pi * ((m : ℝ) + 2⁻¹) = (m : ℝ) * Real.pi + Real.pi / 2 by ring,
            Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
          push_cast
          rfl
        rw [hsin]
      rw [← hR_eq, h1, h2, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos R).le,
        inv_pow, div_eq_inv_mul]
    have htend_top : Tendsto (fun R : ℝ => ‖F (seq R)‖) atTop atTop :=
      (Real.tendsto_exp_div_pow_atTop k).congr' hev_eq
    have htend_nhds : Tendsto (fun R : ℝ => ‖F (seq R)‖) atTop (𝓝 ‖F x0‖) :=
      hF_an.continuousAt.norm.tendsto.comp hseq_nhds
    have hgt : ∀ᶠ R : ℝ in atTop, ‖F x0‖ + 1 < ‖F (seq R)‖ :=
      htend_top.eventually_gt_atTop _
    have hlt : ∀ᶠ R : ℝ in atTop, ‖F (seq R)‖ < ‖F x0‖ + 1 :=
      htend_nhds.eventually_lt_const (by linarith)
    obtain ⟨R, hR1, hR2⟩ := (hgt.and hlt).exists
    linarith
  obtain ⟨b, hb_ex, hb_all⟩ := H 2 (by norm_num) g h hg_ne hh_irr hhg f hf_analytic hnot_ext
  obtain ⟨m, hm⟩ := OMA.S_mo_409717_Proof.exists_nat_eval_ne_zero b hb_ex Nat.cast Nat.cast_injective
  let x : Fin 2 → ℂ := ![0, (m : ℂ)]
  have hx_h : MvPolynomial.eval x h = 0 := by simp [h, x]
  let v : Fin 2 → ℂ := ![1, 0]
  have hv_ne : v ≠ 0 := by
    intro hv
    have := congr_fun hv 0
    simp [v] at this
  have hv_off : ∃ t : ℂ, x + t • v ∈ OMA.S_mo_409717.offZero g := by
    refine ⟨1, ?_⟩
    change MvPolynomial.eval (x + (1 : ℂ) • v) (X 0) ≠ 0
    simp [x, v]
  apply hb_all x hx_h hm v hv_ne hv_off
  have hf_zero : (fun t : ℂ => f (x + t • v)) = fun _ => 0 := by
    ext t
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, v, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, add_zero]
    rw [show (Real.pi : ℂ) * (m : ℂ) = (((m : ℝ) * Real.pi : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_nat_mul_pi, Complex.ofReal_zero, zero_mul]
  rw [hf_zero]
  exact analyticAt_const.meromorphicAt
