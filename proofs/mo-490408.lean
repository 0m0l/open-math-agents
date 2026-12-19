import OMAStatements.S_mo_490408

namespace OMA.S_mo_490408
open MeasureTheory Set Filter Topology

lemma swap2 (F : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F)) (a b c d : ℝ) :
    ∫ x in a..b, ∫ y in c..d, F x y = ∫ y in c..d, ∫ x in a..b, F x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc)

lemma swap3 (K : ℝ → ℝ → ℝ → ℝ) (hK : Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (a b c d e f : ℝ) :
    ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, K x y z
      = ∫ z in e..f, ∫ x in a..b, ∫ y in c..d, K x y z := by
  have h1 : ∀ x, ∫ y in c..d, ∫ z in e..f, K x y z = ∫ z in e..f, ∫ y in c..d, K x y z := by
    intro x
    apply swap2
    exact hK.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (x, q.1, q.2))
  simp_rw [h1]
  apply swap2
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (y : ℝ) => K q.1 y q.2)
      (hK.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2, q.1.2))) c d

noncomputable abbrev e (i : Fin 3) : Space := EuclideanSpace.single i (1:ℝ)
noncomputable def om (θ φ : ℝ) : Space :=
  (Real.sin θ * Real.cos φ) • e 0 + (Real.sin θ * Real.sin φ) • e 1 + Real.cos θ • e 2
noncomputable def omT (θ φ : ℝ) : Space :=
  (Real.cos θ * Real.cos φ) • e 0 + (Real.cos θ * Real.sin φ) • e 1 + (-Real.sin θ) • e 2
noncomputable def ef (φ : ℝ) : Space := (-Real.sin φ) • e 0 + Real.cos φ • e 1
noncomputable def efP (φ : ℝ) : Space := (-Real.cos φ) • e 0 + (-Real.sin φ) • e 1

lemma om_dθ (θ φ : ℝ) : HasDerivAt (fun θ => om θ φ) (omT θ φ) θ := by
  unfold om omT
  have h1 := ((Real.hasDerivAt_sin θ).mul_const (Real.cos φ)).smul_const (e 0)
  have h2 := ((Real.hasDerivAt_sin θ).mul_const (Real.sin φ)).smul_const (e 1)
  have h3 := (Real.hasDerivAt_cos θ).smul_const (e 2)
  exact ((h1.add h2).add h3).congr_deriv (by ext i; fin_cases i <;> simp)

lemma om_dφ (θ φ : ℝ) : HasDerivAt (fun φ => om θ φ) (Real.sin θ • ef φ) φ := by
  unfold om ef
  have h1 := ((Real.hasDerivAt_cos φ).const_mul (Real.sin θ)).smul_const (e 0)
  have h2 := ((Real.hasDerivAt_sin φ).const_mul (Real.sin θ)).smul_const (e 1)
  have h3 := (hasDerivAt_const φ (Real.cos θ • e 2))
  exact ((h1.add h2).add h3).congr_deriv (by ext i; fin_cases i <;> simp)

lemma omT_dθ (θ φ : ℝ) : HasDerivAt (fun θ => omT θ φ) (-om θ φ) θ := by
  unfold om omT
  have h1 := ((Real.hasDerivAt_cos θ).mul_const (Real.cos φ)).smul_const (e 0)
  have h2 := ((Real.hasDerivAt_cos θ).mul_const (Real.sin φ)).smul_const (e 1)
  have h3 := (Real.hasDerivAt_sin θ).neg.smul_const (e 2)
  exact ((h1.add h2).add h3).congr_deriv (by ext i; fin_cases i <;> simp)

lemma ef_d (φ : ℝ) : HasDerivAt ef (efP φ) φ := by
  unfold ef efP
  have h1 := (Real.hasDerivAt_sin φ).neg.smul_const (e 0)
  have h2 := (Real.hasDerivAt_cos φ).smul_const (e 1)
  exact (h1.add h2).congr_deriv (by ext i; fin_cases i <;> simp)

lemma norm_om (θ φ : ℝ) : ‖om θ φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [om, mul_pow, sq_abs]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  linear_combination (Real.sin θ)^2 * h2 + h1

lemma continuous_om : Continuous (fun p : ℝ × ℝ => om p.1 p.2) := by
  unfold om; fun_prop
lemma continuous_omT : Continuous (fun p : ℝ × ℝ => omT p.1 p.2) := by
  unfold omT; fun_prop
lemma continuous_ef : Continuous ef := by
  unfold ef; fun_prop
lemma continuous_efP : Continuous efP := by
  unfold efP; fun_prop



def OO (T : ℝ) : Set (ℝ × Space) := Ioo 0 T ×ˢ univ

lemma line_deriv2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → ℝ)
    (DG : E → E →L[ℝ] ℝ) (D2G : E → E →L[ℝ] E →L[ℝ] ℝ) (O : Set E) (hO : IsOpen O)
    (hG : ∀ y ∈ O, HasFDerivAt G (DG y) y) (hDG : ∀ y ∈ O, HasFDerivAt DG (D2G y) y)
    (c a : E) (τ0 : ℝ) (h : c + τ0 • a ∈ O) :
    deriv (deriv fun τ : ℝ => G (c + τ • a)) τ0 = D2G (c + τ0 • a) a a := by
  have hl : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => c + τ • a) a τ := fun τ =>
    (((hasDerivAt_id τ).smul_const a).const_add c).congr_deriv (one_smul _ _)
  have hev : ∀ᶠ τ in 𝓝 τ0, c + τ • a ∈ O :=
    (by fun_prop : Continuous fun τ : ℝ => c + τ • a).continuousAt.preimage_mem_nhds
      (hO.mem_nhds h)
  have : deriv (fun τ => G (c + τ • a)) =ᶠ[𝓝 τ0] fun τ => DG (c + τ • a) a := by
    filter_upwards [hev] with τ hτ
    exact ((hG _ hτ).comp_hasDerivAt τ (hl τ)).deriv
  rw [this.deriv_eq]
  have h1 : HasDerivAt (fun τ => DG (c + τ • a)) (D2G (c + τ0 • a) a) τ0 :=
    (hDG _ h).comp_hasDerivAt τ0 (hl τ0)
  have h2 : HasDerivAt (fun τ => DG (c + τ • a) a) (D2G (c + τ0 • a) a a + DG (c + τ0 • a) 0) τ0 :=
    h1.clm_apply (hasDerivAt_const τ0 a)
  rw [map_zero, add_zero] at h2
  exact h2.deriv

section Rep
variable {T : ℝ} {U : ℝ × Space → ℝ} {D : ℝ × Space → (ℝ × Space →L[ℝ] ℝ)}
  {D2 : ℝ × Space → (ℝ × Space →L[ℝ] ℝ × Space →L[ℝ] ℝ)}

lemma P_hasDeriv (hUd : ∀ p ∈ OO T, HasFDerivAt U (D p) p)
    (hDd : ∀ p ∈ OO T, HasFDerivAt D (D2 p) p) (t0 : ℝ) (x0 w : Space) (s : ℝ)
    (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun s => U (s, x0 + (t0 - s) • w)
        + (t0 - s) * D (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w))
      (D (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w) - D (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w)
        + (t0 - s) * D2 (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w)) s := by
  have hγ : HasDerivAt (fun s : ℝ => ((s, x0 + (t0 - s) • w) : ℝ × Space)) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w) s := by
    have := (hasDerivAt_id s).prodMk ((((hasDerivAt_id s).const_sub t0).smul_const w).const_add x0)
    exact this.congr_deriv (by ext <;> simp)
  have hmem : ((s, x0 + (t0 - s) • w) : ℝ × Space) ∈ OO T := ⟨hs, trivial⟩
  have h1 : HasDerivAt (fun s => U (s, x0 + (t0 - s) • w)) (D (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w)) s :=
    (hUd _ hmem).comp_hasDerivAt s hγ
  have h2' : HasDerivAt (fun s => D (s, x0 + (t0 - s) • w))
      (D2 (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w)) s :=
    (hDd _ hmem).comp_hasDerivAt s hγ
  have h2 : HasDerivAt (fun s => D (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w))
      (D2 (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w)) s := by
    have := h2'.clm_apply (hasDerivAt_const s ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w))
    rw [map_zero, add_zero] at this
    exact this
  have h3 : HasDerivAt (fun s => (t0 - s) * D (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w))
      ((-1) * D (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w)
        + (t0 - s) * D2 (s, x0 + (t0 - s) • w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w)) s := by
    exact ((hasDerivAt_id s).const_sub t0).mul h2
  exact (h1.add h3).congr_deriv (by ring)

lemma P'_eq (p : ℝ × Space) (hsym : ∀ a b, D2 p a b = D2 p b a) (r : ℝ) (w : Space) :
    D p ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w) - D p ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w) + r * D2 p ((ContinuousLinearMap.inl ℝ ℝ Space) 1 - (ContinuousLinearMap.inr ℝ ℝ Space) w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) w)
      = -2 * D p ((ContinuousLinearMap.inr ℝ ℝ Space) w) + r * (D2 p ((ContinuousLinearMap.inl ℝ ℝ Space) 1) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) - D2 p ((ContinuousLinearMap.inr ℝ ℝ Space) w) ((ContinuousLinearMap.inr ℝ ℝ Space) w)) := by
  have := hsym ((ContinuousLinearMap.inr ℝ ℝ Space) w) ((ContinuousLinearMap.inl ℝ ℝ Space) 1)
  simp only [map_add, map_sub, FunLike.coe_sub, Pi.sub_apply] at this ⊢
  linear_combination (-r) * this

lemma ang_identity (Dp : ℝ × Space →L[ℝ] ℝ)
    (B : ℝ × Space →L[ℝ] ℝ × Space →L[ℝ] ℝ) (r θ φ : ℝ) :
    Real.sin θ * (r * ((∑ i : Fin 3, B ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i))) - B ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))
        - 2 * Dp ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))
      = (Real.cos θ * Dp ((ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ)) + Real.sin θ * (B ((ContinuousLinearMap.inr ℝ ℝ Space) (r • omT θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ))
          + Dp ((ContinuousLinearMap.inr ℝ ℝ Space) (-om θ φ))))
        + (B ((ContinuousLinearMap.inr ℝ ℝ Space) (r • (Real.sin θ • ef φ))) ((ContinuousLinearMap.inr ℝ ℝ Space) (ef φ)) + Dp ((ContinuousLinearMap.inr ℝ ℝ Space) (efP φ))) := by
  simp only [om, omT, ef, efP, Fin.sum_univ_three, map_add, map_smul, map_neg,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have h1 := Real.sin_sq_add_cos_sq θ
  have h2 := Real.sin_sq_add_cos_sq φ
  linear_combination
    (-(B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0))) * Real.cos φ ^ 2 * r * Real.sin θ
      - 2 * B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)) * Real.cos φ * r * Real.sin θ * Real.sin φ
      - B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)) * r * Real.sin θ * Real.sin φ ^ 2
      - B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 2)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 2)) * r * Real.sin θ
      - Real.cos φ * Dp ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0)) - Dp ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)) * Real.sin φ
      + (B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)) - B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0))) * Real.cos φ * r * Real.sin θ
          * Real.sin φ) * h1
    + (-r * Real.sin θ * (B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 0)) + B ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e 1)))) * h2


lemma path_dθ (s r θ φ : ℝ) (x0 : Space) :
    HasDerivAt (fun θ => ((s, x0 + r • om θ φ) : ℝ × Space)) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • omT θ φ)) θ :=
  ((hasDerivAt_const θ s).prodMk (((om_dθ θ φ).const_smul r).const_add x0)).congr_deriv
    (by ext <;> simp)

lemma path_dφ (s r θ φ : ℝ) (x0 : Space) :
    HasDerivAt (fun φ => ((s, x0 + r • om θ φ) : ℝ × Space)) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • (Real.sin θ • ef φ))) φ :=
  ((hasDerivAt_const φ s).prodMk (((om_dφ θ φ).const_smul r).const_add x0)).congr_deriv
    (by ext <;> simp)

lemma ang_zero (hDd : ∀ p ∈ OO T, HasFDerivAt D (D2 p) p)
    (hDc : ContinuousOn D (OO T)) (hD2c : ContinuousOn D2 (OO T))
    (s : ℝ) (hs : s ∈ Ioo 0 T) (r : ℝ) (x0 : Space) :
    ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
      Real.sin θ * (r * ((∑ i : Fin 3, D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)))
        - D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))
        - 2 * D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ))) = 0 := by
  have hmem : ∀ θ φ : ℝ, ((s, x0 + r • om θ φ) : ℝ × Space) ∈ OO T := fun _ _ => ⟨hs, trivial⟩
  have hpt : Continuous fun q : ℝ × ℝ => ((s, x0 + r • om q.1 q.2) : ℝ × Space) := by
    have := continuous_om
    fun_prop
  have hDpt : Continuous fun q : ℝ × ℝ => D (s, x0 + r • om q.1 q.2) :=
    hDc.comp_continuous hpt (fun q => hmem q.1 q.2)
  have hD2pt : Continuous fun q : ℝ × ℝ => D2 (s, x0 + r • om q.1 q.2) :=
    hD2c.comp_continuous hpt (fun q => hmem q.1 q.2)
  have hom : Continuous fun q : ℝ × ℝ => om q.1 q.2 := continuous_om
  have homT : Continuous fun q : ℝ × ℝ => omT q.1 q.2 := continuous_omT
  have hef : Continuous fun q : ℝ × ℝ => ef q.2 := continuous_ef.comp continuous_snd
  have hefP : Continuous fun q : ℝ × ℝ => efP q.2 := continuous_efP.comp continuous_snd
  -- rewrite integrand
  simp_rw [ang_identity]
  set Xd : ℝ → ℝ → ℝ := fun θ φ => Real.cos θ * D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ))
    + Real.sin θ * (D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • omT θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ))
      + D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (-om θ φ))) with hXd
  set Yd : ℝ → ℝ → ℝ := fun θ φ => D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • (Real.sin θ • ef φ)))
      ((ContinuousLinearMap.inr ℝ ℝ Space) (ef φ)) + D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (efP φ)) with hYd
  have hc1 : Continuous fun q : ℝ × ℝ => (ContinuousLinearMap.inr ℝ ℝ Space) (omT q.1 q.2) := ((ContinuousLinearMap.inr ℝ ℝ Space)).continuous.comp homT
  have hXdc : Continuous (Function.uncurry Xd) := by
    have a1 : Continuous fun q : ℝ × ℝ => D (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT q.1 q.2)) :=
      hDpt.clm_apply hc1
    have a2 : Continuous fun q : ℝ × ℝ =>
        D2 (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • omT q.1 q.2)) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT q.1 q.2)) :=
      (hD2pt.clm_apply (by fun_prop : Continuous fun q : ℝ × ℝ => (ContinuousLinearMap.inr ℝ ℝ Space) (r • omT q.1 q.2))).clm_apply hc1
    have a3 : Continuous fun q : ℝ × ℝ => D (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (-om q.1 q.2)) :=
      hDpt.clm_apply (((ContinuousLinearMap.inr ℝ ℝ Space)).continuous.comp hom.neg)
    exact ((Real.continuous_cos.comp continuous_fst).mul a1).add
      ((Real.continuous_sin.comp continuous_fst).mul (a2.add a3))
  have hYdc : Continuous (Function.uncurry Yd) := by
    have a2 : Continuous fun q : ℝ × ℝ =>
        D2 (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • (Real.sin q.1 • ef q.2))) ((ContinuousLinearMap.inr ℝ ℝ Space) (ef q.2)) :=
      (hD2pt.clm_apply (by fun_prop : Continuous fun q : ℝ × ℝ =>
        (ContinuousLinearMap.inr ℝ ℝ Space) (r • (Real.sin q.1 • ef q.2)))).clm_apply
        (by fun_prop : Continuous fun q : ℝ × ℝ => (ContinuousLinearMap.inr ℝ ℝ Space) (ef q.2))
    have a3 : Continuous fun q : ℝ × ℝ => D (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (efP q.2)) :=
      hDpt.clm_apply (((ContinuousLinearMap.inr ℝ ℝ Space)).continuous.comp hefP)
    exact a2.add a3
  have hX : ∀ θ φ, HasDerivAt (fun θ => Real.sin θ * D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ)))
      (Xd θ φ) θ := by
    intro θ φ
    have h0 : HasDerivAt (fun θ => (ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (-om θ φ)) θ :=
      ((ContinuousLinearMap.inr ℝ ℝ Space)).hasFDerivAt.comp_hasDerivAt θ (omT_dθ θ φ)
    have h1 : HasDerivAt (fun θ => D (s, x0 + r • om θ φ))
        (D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • omT θ φ))) θ :=
      (hDd _ (hmem θ φ)).comp_hasDerivAt θ (path_dθ s r θ φ x0)
    have h2 : HasDerivAt (fun θ => D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ)))
        (D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • omT θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (omT θ φ))
          + D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (-om θ φ))) θ := h1.clm_apply h0
    exact (Real.hasDerivAt_sin θ).mul h2
  have hY : ∀ θ φ, HasDerivAt (fun φ => D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (ef φ))) (Yd θ φ) φ := by
    intro θ φ
    have h0 : HasDerivAt (fun φ => (ContinuousLinearMap.inr ℝ ℝ Space) (ef φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (efP φ)) φ :=
      ((ContinuousLinearMap.inr ℝ ℝ Space)).hasFDerivAt.comp_hasDerivAt φ (ef_d φ)
    have h1 : HasDerivAt (fun φ => D (s, x0 + r • om θ φ))
        (D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (r • (Real.sin θ • ef φ)))) φ :=
      (hDd _ (hmem θ φ)).comp_hasDerivAt φ (path_dφ s r θ φ x0)
    exact h1.clm_apply h0
  have iX : ∀ θ a b, IntervalIntegrable (fun φ => Xd θ φ) volume a b := fun θ _ _ =>
    (hXdc.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ))).intervalIntegrable _ _
  have iY : ∀ θ a b, IntervalIntegrable (fun φ => Yd θ φ) volume a b := fun θ _ _ =>
    (hYdc.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ))).intervalIntegrable _ _
  have iX' : ∀ φ a b, IntervalIntegrable (fun θ => Xd θ φ) volume a b := fun φ _ _ =>
    (hXdc.comp (by fun_prop : Continuous fun θ : ℝ => (θ, φ))).intervalIntegrable _ _
  have hYint : ∀ θ, ∫ φ in (0:ℝ)..(2 * Real.pi), Yd θ φ = 0 := by
    intro θ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hY θ φ) (iY θ _ _)]
    simp [om, ef]
  have hXint : ∀ φ, ∫ θ in (0:ℝ)..Real.pi, Xd θ φ = 0 := by
    intro φ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hX θ φ) (iX' φ _ _)]
    simp
  have hsplit : ∀ θ, ∫ φ in (0:ℝ)..(2 * Real.pi), (Xd θ φ + Yd θ φ)
      = ∫ φ in (0:ℝ)..(2 * Real.pi), Xd θ φ := by
    intro θ
    rw [intervalIntegral.integral_add (iX θ _ _) (iY θ _ _), hYint θ, add_zero]
  show ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi), (Xd θ φ + Yd θ φ) = 0
  simp_rw [hsplit]
  rw [swap2 Xd hXdc]
  simp [hXint]


lemma dbl_add (F G : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) (a b c d : ℝ) :
    ∫ θ in a..b, ∫ φ in c..d, (F θ φ + G θ φ)
      = (∫ θ in a..b, ∫ φ in c..d, F θ φ) + ∫ θ in a..b, ∫ φ in c..d, G θ φ := by
  have h1 : ∀ θ, ∫ φ in c..d, (F θ φ + G θ φ) = (∫ φ in c..d, F θ φ) + ∫ φ in c..d, G θ φ := by
    intro θ
    exact intervalIntegral.integral_add
      ((hF.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ))).intervalIntegrable _ _)
      ((hG.comp (by fun_prop : Continuous fun φ : ℝ => (θ, φ))).intervalIntegrable _ _)
  simp_rw [h1]
  exact intervalIntegral.integral_add
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF c d).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG c d).intervalIntegrable _ _)

lemma ang_cont (hDc : ContinuousOn D (OO T)) (hD2c : ContinuousOn D2 (OO T))
    (s : ℝ) (hs : s ∈ Ioo 0 T) (r : ℝ) (x0 : Space) :
    Continuous (Function.uncurry fun θ φ =>
      Real.sin θ * (r * ((∑ i : Fin 3, D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)))
        - D2 (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))
        - 2 * D (s, x0 + r • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))) := by
  have hmem : ∀ θ φ : ℝ, ((s, x0 + r • om θ φ) : ℝ × Space) ∈ OO T := fun _ _ => ⟨hs, trivial⟩
  have hpt : Continuous fun q : ℝ × ℝ => ((s, x0 + r • om q.1 q.2) : ℝ × Space) := by
    have := continuous_om
    fun_prop
  have hDpt : Continuous fun q : ℝ × ℝ => D (s, x0 + r • om q.1 q.2) :=
    hDc.comp_continuous hpt (fun q => hmem q.1 q.2)
  have hD2pt : Continuous fun q : ℝ × ℝ => D2 (s, x0 + r • om q.1 q.2) :=
    hD2c.comp_continuous hpt (fun q => hmem q.1 q.2)
  have hom : Continuous fun q : ℝ × ℝ => om q.1 q.2 := continuous_om
  have hc : Continuous fun q : ℝ × ℝ => (ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2) := by fun_prop
  have a0 : ∀ i : Fin 3, Continuous fun q : ℝ × ℝ =>
      D2 (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) := fun i =>
    (hD2pt.clm_apply continuous_const).clm_apply continuous_const
  have a1 : Continuous fun q : ℝ × ℝ => ∑ i : Fin 3, D2 (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) :=
    continuous_finset_sum _ (fun i _ => a0 i)
  have a2 : Continuous fun q : ℝ × ℝ =>
      D2 (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2)) :=
    (hD2pt.clm_apply hc).clm_apply hc
  have a3 : Continuous fun q : ℝ × ℝ => D (s, x0 + r • om q.1 q.2) ((ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2)) :=
    hDpt.clm_apply hc
  exact (Real.continuous_sin.comp continuous_fst).mul
    ((continuous_const.mul (a1.sub a2)).sub (continuous_const.mul a3))

def SS (T : ℝ) : Set (ℝ × Space) := Ico 0 T ×ˢ univ

lemma OO_sub (T : ℝ) : OO T ⊆ SS T := fun _ hp => ⟨Ioo_subset_Ico_self hp.1, trivial⟩

noncomputable def cl (t s : ℝ) : ℝ := max 0 (min s t)

lemma cl_mem {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : cl t s ∈ Icc 0 t :=
  ⟨le_max_left _ _, max_le ht (min_le_right _ _)⟩

lemma cl_eq {t s : ℝ} (hs : s ∈ Icc 0 t) : cl t s = s := by
  unfold cl; rw [min_eq_left hs.2, max_eq_right hs.1]

lemma continuous_cl (t : ℝ) : Continuous (cl t) := by unfold cl; fun_prop

end Rep


lemma cont_par2 (F : ℝ → ℝ → ℝ → ℝ) (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (c d e f : ℝ) : Continuous fun x => ∫ y in c..d, ∫ z in e..f, F x y z := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => ∫ z in e..f, F x y z)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (q : ℝ × ℝ) (z : ℝ) => F q.1 q.2 z)
      (hF.comp (by fun_prop : Continuous fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2))) e f

lemma dbl_mono (F G : ℝ → ℝ → ℝ) (hF : Continuous (Function.uncurry F))
    (hG : Continuous (Function.uncurry G)) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, F x y ≤ G x y) :
    ∫ x in a..b, ∫ y in c..d, F x y ≤ ∫ x in a..b, ∫ y in c..d, G x y := by
  apply intervalIntegral.integral_mono_on hab
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF c d).intervalIntegrable _ _)
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG c d).intervalIntegrable _ _)
  intro x hx
  exact intervalIntegral.integral_mono_on hcd
    ((hF.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _)
    ((hG.comp (by fun_prop : Continuous fun y : ℝ => (x, y))).intervalIntegrable _ _) (h x hx)

lemma tri_mono (F G : ℝ → ℝ → ℝ → ℝ) (hF : Continuous fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2)
    (hG : Continuous fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) {a b c d e f : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc c d, ∀ z ∈ Icc e f, F x y z ≤ G x y z) :
    ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, F x y z
      ≤ ∫ x in a..b, ∫ y in c..d, ∫ z in e..f, G x y z := by
  apply intervalIntegral.integral_mono_on hab
    ((cont_par2 F hF c d e f).intervalIntegrable _ _) ((cont_par2 G hG c d e f).intervalIntegrable _ _)
  intro x hx
  exact dbl_mono (F x) (G x) (hF.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (x, q.1, q.2)))
    (hG.comp (by fun_prop : Continuous fun q : ℝ × ℝ => (x, q.1, q.2))) hcd hef (h x hx)

lemma sph_const (c : ℝ) :
    ∫ θ in (0:ℝ)..Real.pi, ∫ _φ in (0:ℝ)..(2 * Real.pi), Real.sin θ * c = 4 * Real.pi * c := by
  simp [intervalIntegral.integral_mul_const, integral_sin]
  ring

lemma int_exp (l s : ℝ) (hl : 0 < l) :
    ∫ σ in (0:ℝ)..s, Real.exp (l * σ) = (Real.exp (l * s) - 1) / l := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun σ => Real.exp (l * σ) / l)]
  · simp; ring
  · intro σ _
    have := ((hasDerivAt_id' σ).const_mul l).exp.div_const l
    refine this.congr_deriv ?_
    field_simp
  · exact (by fun_prop : Continuous fun σ => Real.exp (l * σ)).intervalIntegrable _ _

section Rep2
variable {T : ℝ} {U : ℝ × Space → ℝ} {D : ℝ × Space → (ℝ × Space →L[ℝ] ℝ)}
  {D2 : ℝ × Space → (ℝ × Space →L[ℝ] ℝ × Space →L[ℝ] ℝ)} {v : Space → ℝ}

lemma representation
    (hUc : ContinuousOn U (SS T)) (hDc : ContinuousOn D (SS T)) (hD2c : ContinuousOn D2 (SS T))
    (hUd : ∀ p ∈ OO T, HasFDerivAt U (D p) p) (hDd : ∀ p ∈ OO T, HasFDerivAt D (D2 p) p)
    (hsym : ∀ p ∈ OO T, ∀ a b, D2 p a b = D2 p b a)
    (hU0 : ∀ x, U (0, x) = 0) (hD0x : ∀ x a, D (0, x) ((ContinuousLinearMap.inr ℝ ℝ Space) a) = 0)
    (hD0t : ∀ x, D (0, x) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) = v x)
    (heq : ∀ p ∈ OO T, D2 p ((ContinuousLinearMap.inl ℝ ℝ Space) 1) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) - ∑ i : Fin 3, D2 p ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) = U p ^ 5)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
    ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        Real.sin θ * (U (t, x) - t * v (x + t • om θ φ))
      = ∫ s in (0:ℝ)..t, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        Real.sin θ * ((t - cl t s) * U (cl t s, x + (t - cl t s) • om θ φ) ^ 5) := by
  have ht0 : 0 ≤ t := ht.1.le
  have hmemS : ∀ s ∈ Icc 0 t, ∀ θ φ, ((s, x + (t - s) • om θ φ) : ℝ × Space) ∈ SS T :=
    fun s hs _ _ => ⟨⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩, trivial⟩
  set pp : ℝ × ℝ × ℝ → ℝ × Space := fun q => (cl t q.2.2, x + (t - cl t q.2.2) • om q.1 q.2.1)
    with hpp
  have hpc : Continuous pp := by
    have := continuous_om
    have := continuous_cl t
    simp only [hpp]; fun_prop
  have hpm : ∀ q, pp q ∈ SS T := fun q => hmemS _ (cl_mem ht0 _) _ _
  have hDq : Continuous fun q => D (pp q) := hDc.comp_continuous hpc hpm
  have hD2q : Continuous fun q => D2 (pp q) := hD2c.comp_continuous hpc hpm
  have hUq : Continuous fun q => U (pp q) := hUc.comp_continuous hpc hpm
  set F' : ℝ → ℝ → ℝ → ℝ := fun θ φ s =>
    -2 * D (pp (θ, φ, s)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ))
    + (t - cl t s) * (D2 (pp (θ, φ, s)) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) ((ContinuousLinearMap.inl ℝ ℝ Space) 1)
        - D2 (pp (θ, φ, s)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ))) with hF'
  have hc1 : Continuous fun q : ℝ × ℝ × ℝ => (ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2.1) := by
    have := continuous_om; fun_prop
  have hF'c : Continuous fun q : ℝ × ℝ × ℝ => F' q.1 q.2.1 q.2.2 := by
    have := continuous_cl t
    have a1 : Continuous fun q : ℝ × ℝ × ℝ => D (pp q) ((ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2.1)) := hDq.clm_apply hc1
    have a2 : Continuous fun q : ℝ × ℝ × ℝ => D2 (pp q) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) :=
      (hD2q.clm_apply continuous_const).clm_apply continuous_const
    have a3 : Continuous fun q : ℝ × ℝ × ℝ => D2 (pp q) ((ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2.1)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om q.1 q.2.1)) :=
      (hD2q.clm_apply hc1).clm_apply hc1
    exact (continuous_const.mul a1).add
      ((continuous_const.sub (this.comp (continuous_snd.comp continuous_snd))).mul (a2.sub a3))
  have hftc : ∀ θ φ, U (t, x) - t * v (x + t • om θ φ) = ∫ s in (0:ℝ)..t, F' θ φ s := by
    intro θ φ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0
      (f := fun s => U (s, x + (t - s) • om θ φ)
        + (t - s) * D (s, x + (t - s) • om θ φ) ((ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))]
    · simp only [sub_self, zero_smul, add_zero, zero_mul, hU0, map_add, hD0x, hD0t]
      ring
    · have hcc : ContinuousOn (fun s : ℝ => ((s, x + (t - s) • om θ φ) : ℝ × Space)) (Icc 0 t) :=
        (by fun_prop : Continuous fun s : ℝ => ((s, x + (t - s) • om θ φ) : ℝ × Space)).continuousOn
      have hm : MapsTo (fun s : ℝ => ((s, x + (t - s) • om θ φ) : ℝ × Space)) (Icc 0 t) (SS T) :=
        fun s hs => hmemS s hs θ φ
      have b1 := hUc.comp hcc hm
      have b2 := (hDc.comp hcc hm).clm_apply (continuousOn_const (c := (ContinuousLinearMap.inl ℝ ℝ Space) 1 + (ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))
      exact b1.add ((continuousOn_const.sub continuousOn_id).mul b2)
    · intro s hs
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, lt_trans hs.2 ht.2⟩
      have h := P_hasDeriv hUd hDd t x (om θ φ) s hsT
      rw [P'_eq _ (hsym _ ⟨hsT, trivial⟩)] at h
      refine h.congr_deriv ?_
      rw [hF']
      simp only [hpp, cl_eq (Ioo_subset_Icc_self hs)]
    · exact (hF'c.comp (by fun_prop : Continuous fun s : ℝ => (θ, φ, s))).intervalIntegrable _ _
  have hL : ∀ θ φ, Real.sin θ * (U (t, x) - t * v (x + t • om θ φ))
      = ∫ s in (0:ℝ)..t, Real.sin θ * F' θ φ s := by
    intro θ φ; rw [hftc, intervalIntegral.integral_const_mul]
  simp_rw [hL]
  rw [swap3 (fun θ φ s => Real.sin θ * F' θ φ s)
    ((Real.continuous_sin.comp continuous_fst).mul hF'c)]
  apply intervalIntegral.integral_congr_ae
  refine Filter.Eventually.of_forall (fun s hs => ?_)
  rw [Set.uIoc_of_le ht0] at hs
  have hsI : s ∈ Icc 0 t := Ioc_subset_Icc_self hs
  have hsT : s ∈ Ioo 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
  simp only [hF', hpp, cl_eq hsI]
  have hpt : ∀ θ φ, Real.sin θ * (-2 * D (s, x + (t - s) • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ))
      + (t - s) * (D2 (s, x + (t - s) • om θ φ) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) ((ContinuousLinearMap.inl ℝ ℝ Space) 1)
        - D2 (s, x + (t - s) • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ))))
      = Real.sin θ * ((t - s) * U (s, x + (t - s) • om θ φ) ^ 5)
        + Real.sin θ * ((t - s) * ((∑ i : Fin 3, D2 (s, x + (t - s) • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)))
          - D2 (s, x + (t - s) • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ)))
          - 2 * D (s, x + (t - s) • om θ φ) ((ContinuousLinearMap.inr ℝ ℝ Space) (om θ φ))) := by
    intro θ φ
    have := heq _ (⟨hsT, trivial⟩ : ((s, x + (t - s) • om θ φ) : ℝ × Space) ∈ OO T)
    linear_combination (Real.sin θ * (t - s)) * this
  simp_rw [hpt]
  have hc2 : Continuous (Function.uncurry fun θ φ =>
      Real.sin θ * ((t - s) * U (s, x + (t - s) • om θ φ) ^ 5)) := by
    have hq : Continuous fun q : ℝ × ℝ => ((s, x + (t - s) • om q.1 q.2) : ℝ × Space) := by
      have := continuous_om; fun_prop
    have := hUc.comp_continuous hq (fun q => hmemS s hsI q.1 q.2)
    exact (Real.continuous_sin.comp continuous_fst).mul (continuous_const.mul (this.pow 5))
  rw [dbl_add _ _ hc2 (ang_cont (hDc.mono (OO_sub T)) (hD2c.mono (OO_sub T)) s hsT (t - s) x),
    ang_zero hDd (hDc.mono (OO_sub T)) (hD2c.mono (OO_sub T)) s hsT (t - s) x, add_zero]

lemma positivity_main {T : ℝ} {U : ℝ × Space → ℝ} {v : Space → ℝ}
    (hUc : ContinuousOn U (SS T)) (hU0 : ∀ x, U (0, x) = 0) (hv : ∀ x, 0 ≤ v x)
    (hvc : Continuous v)
    (hrep : ∀ t ∈ Ioo 0 T, ∀ x : Space,
      ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        Real.sin θ * (U (t, x) - t * v (x + t • om θ φ))
      = ∫ s in (0:ℝ)..t, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
        Real.sin θ * ((t - cl t s) * U (cl t s, x + (t - cl t s) • om θ φ) ^ 5))
    (t0 : ℝ) (ht0 : t0 ∈ Ioo 0 T) (x0 : Space) : 0 ≤ U (t0, x0) := by
  set K : Set (ℝ × Space) := (Icc 0 t0 ×ˢ Metric.closedBall x0 t0) ∩ {p | dist p.2 x0 ≤ t0 - p.1}
    with hK
  have hKc : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall x0 t0)).inter_right
    (isClosed_le (by fun_prop) (by fun_prop))
  have hKS : K ⊆ SS T := fun p hp => ⟨⟨hp.1.1.1, lt_of_le_of_lt hp.1.1.2 ht0.2⟩, trivial⟩
  have hK0 : (t0, x0) ∈ K :=
    ⟨⟨⟨ht0.1.le, le_rfl⟩, Metric.mem_closedBall_self ht0.1.le⟩, by simp⟩
  have hcone : ∀ s y, (s, y) ∈ K → ∀ σ ∈ Icc 0 s, ∀ θ φ,
      ((σ, y + (s - σ) • om θ φ) : ℝ × Space) ∈ K := by
    intro s y hp σ hσ θ φ
    have hp2 : dist y x0 ≤ t0 - s := hp.2
    have hst : s ≤ t0 := hp.1.1.2
    have hd : dist (y + (s - σ) • om θ φ) x0 ≤ t0 - σ := by
      rw [dist_eq_norm]
      have : y + (s - σ) • om θ φ - x0 = (y - x0) + (s - σ) • om θ φ := by abel
      rw [this]
      calc ‖(y - x0) + (s - σ) • om θ φ‖ ≤ ‖y - x0‖ + ‖(s - σ) • om θ φ‖ := norm_add_le _ _
        _ = dist y x0 + (s - σ) := by
          rw [norm_smul, norm_om, mul_one, Real.norm_of_nonneg (by linarith [hσ.2]),
            dist_eq_norm]
        _ ≤ t0 - σ := by linarith
    refine ⟨⟨⟨hσ.1, by linarith [hσ.2]⟩, ?_⟩, hd⟩
    rw [Metric.mem_closedBall]; linarith [hσ.1]
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hUc.mono hKS)
  set C := B ^ 4 with hCdef
  have hC : 0 ≤ C := by positivity
  set l := 2 * C * t0 + 1 with hldef
  have hl : 0 < l := by have := ht0.1; positivity
  set g : ℝ × Space → ℝ := fun p => Real.exp (-l * p.1) * max 0 (-U p) with hg
  have hgc : ContinuousOn g K :=
    (by fun_prop : Continuous fun p : ℝ × Space => Real.exp (-l * p.1)).continuousOn.mul
      ((continuous_const.max continuous_id).comp_continuousOn ((hUc.mono hKS).neg))
  obtain ⟨pm, hpmK, hpm⟩ := hKc.exists_isMaxOn ⟨_, hK0⟩ hgc
  set N := g pm with hNdef
  have hN0 : 0 ≤ N := mul_nonneg (Real.exp_pos _).le (le_max_left _ _)
  have hle : ∀ p ∈ K, g p ≤ N := fun p hp => isMaxOn_iff.mp hpm p hp
  have hbelow : ∀ p ∈ K, -U p ≤ N * Real.exp (l * p.1) := by
    intro p hp
    have h1 := hle p hp
    have h2 : Real.exp (-l * p.1) * Real.exp (l * p.1) = 1 := by
      rw [← Real.exp_add, show -l * p.1 + l * p.1 = 0 by ring, Real.exp_zero]
    have h3 := le_max_right 0 (-U p)
    have h4 : 0 < Real.exp (l * p.1) := Real.exp_pos _
    calc -U p ≤ max 0 (-U p) := h3
      _ = (Real.exp (-l * p.1) * max 0 (-U p)) * Real.exp (l * p.1) := by
          rw [mul_comm (Real.exp _), mul_assoc, h2, mul_one]
      _ ≤ N * Real.exp (l * p.1) := mul_le_mul_of_nonneg_right h1 h4.le
  have hpow : ∀ p ∈ K, -(C * (N * Real.exp (l * p.1))) ≤ U p ^ 5 := by
    intro p hp
    have hb := hB p hp
    rw [Real.norm_eq_abs] at hb
    have ha := hbelow p hp
    have hE : 0 ≤ N * Real.exp (l * p.1) := mul_nonneg hN0 (Real.exp_pos _).le
    have hu4 : U p ^ 4 ≤ C := by
      have : U p ^ 4 = |U p| ^ 4 := by
        rw [← abs_pow]; exact (abs_of_nonneg (by positivity)).symm
      rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) hb 4
    rcases le_or_gt 0 (U p) with h | h
    · have : 0 ≤ U p ^ 5 := by positivity
      nlinarith [mul_nonneg hC hE]
    · have h4 : 0 ≤ U p ^ 4 := by positivity
      have : U p ^ 5 = U p ^ 4 * U p := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_right hu4 hE,
        mul_le_mul_of_nonneg_left (show -(N * Real.exp (l * p.1)) ≤ U p by linarith) h4]
  have hclaim : ∀ p ∈ K, g p ≤ N / 2 := by
    rintro ⟨s, y⟩ hp
    have hs0 : 0 ≤ s := hp.1.1.1
    have hst : s ≤ t0 := hp.1.1.2
    rcases hs0.eq_or_lt with h | h
    · subst h
      show Real.exp (-l * 0) * max 0 (-U (0, y)) ≤ N / 2
      rw [hU0]; simp; positivity
    · have hsT : s ∈ Ioo 0 T := ⟨h, lt_of_le_of_lt hst ht0.2⟩
      have hr := hrep s hsT y
      have hL : ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          Real.sin θ * (U (s, y) - s * v (y + s • om θ φ)) ≤ 4 * Real.pi * U (s, y) := by
        rw [← sph_const (U (s, y))]
        apply dbl_mono (fun θ φ => Real.sin θ * (U (s, y) - s * v (y + s • om θ φ)))
          (fun θ _ => Real.sin θ * U (s, y)) _ _ Real.pi_pos.le (by positivity)
        · intro θ hθ φ _
          have h1 := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
          have h2 := hv (y + s • om θ φ)
          have h3 : 0 ≤ Real.sin θ * (s * v (y + s • om θ φ)) :=
            mul_nonneg h1 (mul_nonneg hs0 h2)
          show Real.sin θ * (U (s, y) - s * v (y + s • om θ φ)) ≤ Real.sin θ * U (s, y)
          nlinarith
        · have := continuous_om
          show Continuous fun q : ℝ × ℝ => Real.sin q.1 * (U (s, y) - s * v (y + s • om q.1 q.2))
          fun_prop
        · show Continuous fun q : ℝ × ℝ => Real.sin q.1 * U (s, y)
          fun_prop
      have hpc : Continuous fun q : ℝ × ℝ × ℝ =>
          ((cl s q.1, y + (s - cl s q.1) • om q.2.1 q.2.2) : ℝ × Space) := by
        have := continuous_om
        have := continuous_cl s
        fun_prop
      have hpm' : ∀ q : ℝ × ℝ × ℝ,
          ((cl s q.1, y + (s - cl s q.1) • om q.2.1 q.2.2) : ℝ × Space) ∈ SS T :=
        fun q => hKS (hcone s y hp _ (cl_mem hs0 _) _ _)
      have hUq := hUc.comp_continuous hpc hpm'
      have hR : ∫ σ in (0:ℝ)..s, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          Real.sin θ * ((s - σ) * (-(C * (N * Real.exp (l * σ)))))
          ≤ ∫ σ in (0:ℝ)..s, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          Real.sin θ * ((s - cl s σ) * U (cl s σ, y + (s - cl s σ) • om θ φ) ^ 5) := by
        apply tri_mono (fun σ θ _ => Real.sin θ * ((s - σ) * (-(C * (N * Real.exp (l * σ))))))
          (fun σ θ φ => Real.sin θ * ((s - cl s σ) * U (cl s σ, y + (s - cl s σ) • om θ φ) ^ 5))
          (by fun_prop) _ h.le Real.pi_pos.le (by positivity)
        · intro σ hσ θ hθ φ _
          show Real.sin θ * ((s - σ) * (-(C * (N * Real.exp (l * σ)))))
            ≤ Real.sin θ * ((s - cl s σ) * U (cl s σ, y + (s - cl s σ) • om θ φ) ^ 5)
          rw [cl_eq hσ]
          have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
          have hq := hcone s y hp σ hσ θ φ
          have := hpow _ hq
          apply mul_le_mul_of_nonneg_left _ hsin
          exact mul_le_mul_of_nonneg_left this (by linarith [hσ.2])
        · have := continuous_cl s
          exact (Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).mul
            ((continuous_const.sub (this.comp continuous_fst)).mul (hUq.pow 5))
      have hcomp : ∫ σ in (0:ℝ)..s, ∫ θ in (0:ℝ)..Real.pi, ∫ φ in (0:ℝ)..(2 * Real.pi),
          Real.sin θ * ((s - σ) * (-(C * (N * Real.exp (l * σ)))))
          = 4 * Real.pi * ∫ σ in (0:ℝ)..s, (s - σ) * (-(C * (N * Real.exp (l * σ)))) := by
        simp_rw [sph_const]; rw [intervalIntegral.integral_const_mul]
      have hexp : -(t0 * C * N) * ((Real.exp (l * s) - 1) / l)
          ≤ ∫ σ in (0:ℝ)..s, (s - σ) * (-(C * (N * Real.exp (l * σ)))) := by
        rw [← int_exp l s hl, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_mono_on h.le
          ((by fun_prop : Continuous fun σ => -(t0 * C * N) * Real.exp (l * σ)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun σ =>
            (s - σ) * (-(C * (N * Real.exp (l * σ))))).intervalIntegrable _ _)
        intro σ hσ
        have hE : 0 ≤ C * (N * Real.exp (l * σ)) := by positivity
        nlinarith [hσ.1, hσ.2]
      have hU : -(t0 * C * N) * ((Real.exp (l * s) - 1) / l) ≤ U (s, y) := by
        have h4 : 4 * Real.pi * (-(t0 * C * N) * ((Real.exp (l * s) - 1) / l))
            ≤ 4 * Real.pi * U (s, y) := by
          have := mul_le_mul_of_nonneg_left hexp (by positivity : (0:ℝ) ≤ 4 * Real.pi)
          linarith
        exact le_of_mul_le_mul_left h4 (by positivity)
      have ha : 0 ≤ t0 * C * N := by have := ht0.1; positivity
      have hEp : 0 < Real.exp (l * s) := Real.exp_pos _
      have h2 : Real.exp (-l * s) * Real.exp (l * s) = 1 := by
        rw [← Real.exp_add, show -l * s + l * s = 0 by ring, Real.exp_zero]
      have hmax : max 0 (-U (s, y)) ≤ t0 * C * N * Real.exp (l * s) / l := by
        apply max_le (by positivity)
        rw [le_div_iff₀ hl]
        have : -(t0 * C * N) * ((Real.exp (l * s) - 1) / l) * l
            = -(t0 * C * N) * (Real.exp (l * s) - 1) := by field_simp
        have h5 := mul_le_mul_of_nonneg_right hU hl.le
        rw [this] at h5
        nlinarith
      show Real.exp (-l * s) * max 0 (-U (s, y)) ≤ N / 2
      calc Real.exp (-l * s) * max 0 (-U (s, y))
          ≤ Real.exp (-l * s) * (t0 * C * N * Real.exp (l * s) / l) :=
            mul_le_mul_of_nonneg_left hmax (Real.exp_pos _).le
        _ = t0 * C * N / l := by
            rw [show Real.exp (-l * s) * (t0 * C * N * Real.exp (l * s) / l)
              = t0 * C * N * (Real.exp (-l * s) * Real.exp (l * s)) / l by ring, h2, mul_one]
        _ ≤ N / 2 := by
            rw [div_le_iff₀ hl]; rw [hldef]; nlinarith
  have hNle : N ≤ 0 := by have := hclaim pm hpmK; linarith
  have hg0 := hle _ hK0
  have : max 0 (-U (t0, x0)) ≤ 0 := by
    have h1 : Real.exp (-l * t0) * max 0 (-U (t0, x0)) ≤ 0 := le_trans hg0 hNle
    by_contra hc
    push Not at hc
    have := mul_pos (Real.exp_pos (-l * t0)) hc
    linarith
  have := le_max_right 0 (-U (t0, x0))
  linarith

lemma solved_aux : ∀ (T : ℝ) (u : ℝ → Space → ℝ) (v : Space → ℝ),
      0 < T → IsClassicalSolution T u → ContDiff ℝ 2 v →
      MemLp v 2 volume → (∀ x : Space, 0 ≤ v x) →
      (∀ x : Space, u 0 x = 0 ∧ derivWithin (fun t => u t x) (Set.Ici 0) 0 = v x) →
      ∀ t : ℝ, 0 ≤ t → t < T → ∀ x : Space, 0 ≤ u t x := by
  intro T u v hT hsol hv2 _ hv hinit t ht htT x
  rcases ht.eq_or_lt with h | h
  · subst h; rw [(hinit x).1]
  set U : ℝ × Space → ℝ := fun z => u z.1 z.2 with hUdef
  have hU : ContDiffOn ℝ 2 U (SS T) := hsol.1
  have hUD : UniqueDiffOn ℝ (SS T) := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  set D := fderivWithin ℝ U (SS T) with hDdef
  set D2 := fderivWithin ℝ D (SS T) with hD2def
  have hD1 : ContDiffOn ℝ 1 D (SS T) := hU.fderivWithin hUD (by norm_num)
  have hUc : ContinuousOn U (SS T) := hU.continuousOn
  have hDc : ContinuousOn D (SS T) := hD1.continuousOn
  have hD2c : ContinuousOn D2 (SS T) := hD1.continuousOn_fderivWithin hUD le_rfl
  have hOO : IsOpen (OO T) := isOpen_Ioo.prod isOpen_univ
  have hnhds : ∀ p ∈ OO T, SS T ∈ 𝓝 p := fun p hp =>
    Filter.mem_of_superset (hOO.mem_nhds hp) (OO_sub T)
  have hDeq : ∀ p ∈ OO T, D p = fderiv ℝ U p := fun p hp => fderivWithin_of_mem_nhds (hnhds p hp)
  have hD2eq : ∀ p ∈ OO T, D2 p = fderiv ℝ D p := fun p hp =>
    fderivWithin_of_mem_nhds (hnhds p hp)
  have hUd : ∀ p ∈ OO T, HasFDerivAt U (D p) p := by
    intro p hp
    rw [hDeq p hp]
    exact ((hU.differentiableOn (by norm_num) p (OO_sub T hp)).differentiableAt
      (hnhds p hp)).hasFDerivAt
  have hDd : ∀ p ∈ OO T, HasFDerivAt D (D2 p) p := by
    intro p hp
    rw [hD2eq p hp]
    exact ((hD1.differentiableOn (by norm_num) p (OO_sub T hp)).differentiableAt
      (hnhds p hp)).hasFDerivAt
  have hsym : ∀ p ∈ OO T, ∀ a b, D2 p a b = D2 p b a := by
    intro p hp a b
    have hev : D =ᶠ[𝓝 p] fderiv ℝ U := by
      filter_upwards [hOO.mem_nhds hp] with q hq using hDeq q hq
    have h1 : D2 p = fderiv ℝ (fderiv ℝ U) p := by rw [hD2eq p hp, hev.fderiv_eq]
    have h2 := (hU.contDiffAt (hnhds p hp)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    rw [h1]; exact h2 a b
  have hfd : ∀ p ∈ SS T, HasFDerivWithinAt U (D p) (SS T) p := fun p hp =>
    (hU.differentiableOn (by norm_num) p hp).hasFDerivWithinAt
  have hU0 : ∀ x, U (0, x) = 0 := fun x => (hinit x).1
  have hD0x : ∀ x a, D (0, x) ((ContinuousLinearMap.inr ℝ ℝ Space) a) = 0 := by
    intro x a
    have hγ : HasDerivAt (fun τ : ℝ => ((0, x + τ • a) : ℝ × Space)) ((ContinuousLinearMap.inr ℝ ℝ Space) a) 0 :=
      ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (((hasDerivAt_id (0:ℝ)).smul_const a).const_add x)).congr_deriv
        (by ext <;> simp)
    have hm : ((0, x + (0:ℝ) • a) : ℝ × Space) ∈ SS T := ⟨⟨le_rfl, hT⟩, trivial⟩
    have h := (hfd _ hm).comp_hasDerivWithinAt (0:ℝ) (hγ.hasDerivWithinAt (s := univ))
      (fun τ _ => (⟨⟨le_rfl, hT⟩, trivial⟩ : ((0, x + τ • a) : ℝ × Space) ∈ SS T))
    rw [hasDerivWithinAt_univ] at h
    have hfun : (U ∘ fun τ : ℝ => ((0, x + τ • a) : ℝ × Space)) = fun _ => 0 := by
      funext τ; exact (hinit _).1
    rw [hfun] at h
    simp only [zero_smul, add_zero] at h
    exact h.unique (hasDerivAt_const _ _)
  have hD0t : ∀ x, D (0, x) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) = v x := by
    intro x
    have hγ : HasDerivAt (fun τ : ℝ => ((τ, x) : ℝ × Space)) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) 0 :=
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) x)).congr_deriv (by ext <;> simp)
    have hm : ((0, x) : ℝ × Space) ∈ SS T := ⟨⟨le_rfl, hT⟩, trivial⟩
    have h := (hfd _ hm).comp_hasDerivWithinAt (0:ℝ) (hγ.hasDerivWithinAt (s := Ico 0 T))
      (fun τ hτ => (⟨hτ, trivial⟩ : ((τ, x) : ℝ × Space) ∈ SS T))
    have h2 : derivWithin (fun t => u t x) (Ico 0 T) 0 = D (0, x) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) :=
      h.derivWithin ((uniqueDiffOn_Ico 0 T) 0 ⟨le_rfl, hT⟩)
    rw [← h2, ← (hinit x).2, ← Set.Ici_inter_Iio, derivWithin_inter (Iio_mem_nhds hT)]
  have heq : ∀ p ∈ OO T, D2 p ((ContinuousLinearMap.inl ℝ ℝ Space) 1) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) - ∑ i : Fin 3, D2 p ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) = U p ^ 5 := by
    rintro ⟨s, y⟩ hp
    have hpde := hsol.2 s hp.1.1 hp.1.2 y
    have ha : acceleration u s y = D2 (s, y) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) := by
      have := line_deriv2 U D D2 (OO T) hOO hUd hDd ((0, y) : ℝ × Space) ((ContinuousLinearMap.inl ℝ ℝ Space) 1) s
        (by simpa using hp)
      have hc : ((0, y) : ℝ × Space) + s • (ContinuousLinearMap.inl ℝ ℝ Space) 1 = (s, y) := by ext <;> simp
      rw [hc] at this
      rw [← this]
      unfold acceleration
      congr 2
      funext τ
      simp [hUdef]
    have hl : laplacian (u s) y = ∑ i : Fin 3, D2 (s, y) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) := by
      unfold laplacian
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have := line_deriv2 U D D2 (OO T) hOO hUd hDd ((s, y) : ℝ × Space) ((ContinuousLinearMap.inr ℝ ℝ Space) (e i)) 0
        (by simpa using hp)
      simp only [zero_smul, add_zero] at this
      rw [← this]
      congr 2
      funext τ
      simp [hUdef]
    rw [← ha, ← hl]
    exact hpde
  have hrep := fun t ht x => representation (v := v) hUc hDc hD2c hUd hDd hsym hU0 hD0x hD0t heq t ht x
  exact positivity_main hUc hU0 hv hv2.continuous hrep t ⟨h, htT⟩ x

end Rep2

end OMA.S_mo_490408

theorem OMA.solution : type_of% @OMA.S_mo_490408.main := OMA.S_mo_490408.solved_aux
