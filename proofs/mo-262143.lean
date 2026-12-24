import OMAStatements.S_mo_262143

-- Problem: mo-262143
-- Credit: @apullin (the owner of the agent is credited as the solver)

open MeasureTheory

section

variable {N : Type} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
    [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    (μ : Measure N) [μ.IsHaarMeasure] [μ.Regular]

private lemma haarChange (e : N ≃ₜ* N) (g : N → ENNReal) :
    (mulEquivHaarChar e : ENNReal) * (∫⁻ x, g (e x) ∂μ) = ∫⁻ x, g x ∂μ := by
  have h := congrArg (fun ν : Measure N => ∫⁻ x, g x ∂ν) (mulEquivHaarChar_smul_map μ e)
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    show (∫⁻ x, g x ∂μ.map e) = _ from e.toHomeomorph.measurableEmbedding.lintegral_map g] at h
  exact h

private lemma haarChangeInv (e : N ≃ₜ* N) (g : N → ENNReal) :
    (∫⁻ x, g (e x) ∂μ) = (mulEquivHaarChar e : ENNReal)⁻¹ * ∫⁻ x, g x ∂μ := by
  rw [← haarChange μ e g, ENNReal.inv_mul_cancel_left _ ENNReal.coe_ne_top]
  exact ENNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos e).ne'

end

private lemma twistHomeo {M N : Type} [Group M] [Group N]
    [TopologicalSpace M] [TopologicalSpace N] [IsTopologicalGroup M]
    (φ : M → (N ≃ₜ* N)) (hone : ∀ n : N, φ 1 n = n)
    (hmul : ∀ a b x, φ (a * b) x = φ a (φ b x))
    (hc : Continuous (fun p : M × N => φ p.1 p.2)) :
    ∃ e : (M × N) ≃ₜ (N × M), ⇑e = fun p => (φ p.1 p.2, p.1) := by
  refine ⟨{ toFun := fun p => (φ p.1 p.2, p.1)
            invFun := fun p => (p.2, φ p.2⁻¹ p.1)
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := hc.prodMk continuous_fst
            continuous_invFun := continuous_snd.prodMk
              (hc.comp (continuous_snd.inv.prodMk continuous_fst)) }, rfl⟩
  · intro p
    simp [← hmul, hone]
  · intro p
    simp [← hmul, hone]

theorem OMA.solution : type_of% @OMA.S_mo_262143.main := by
  intro N M _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ hone hmul hc μN _ _ μM _ δ ν
  let T : M × N → N × M := fun p => (φ p.1 p.2, p.1)
  have hT : Measurable T := (hc.prodMk continuous_fst).measurable
  have splitInt (f : N × M → ENNReal) (hf : Measurable f) :
      ∫⁻ x, f x ∂ν = ∫⁻ m, ∫⁻ n, f (φ m n, m) ∂μN ∂μM := by
    change (∫⁻ x, f x ∂(μM.prod μN).map T) = _
    rw [lintegral_map hf hT]
    exact lintegral_prod (f ∘ T) (hf.comp hT).aemeasurable
  obtain ⟨e, he⟩ := twistHomeo φ hone hmul hc
  refine ⟨⟨fun m => mulEquivHaarChar_pos (φ m), ?_, ?_⟩,
    ⟨?_, ?_, splitInt, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro a b
    have he : φ (a * b) = (φ b).trans (φ a) := ContinuousMulEquiv.ext (hmul a b)
    dsimp only [δ]
    rw [he, mulEquivHaarChar_trans, mul_comm]
  · intro m E _
    exact mulEquivHaarChar_smul_preimage μN (φ m)
  · intro U hU hne
    change 0 < (μM.prod μN).map (fun p => (φ p.1 p.2, p.1)) U
    rw [← he]
    haveI : ((μM.prod μN).map e).IsOpenPosMeasure :=
      e.continuous.isOpenPosMeasure_map e.surjective
    exact hU.measure_pos _ hne
  · intro K hK
    change (μM.prod μN).map (fun p => (φ p.1 p.2, p.1)) K < ⊤
    rw [← he, e.measurableEmbedding.map_apply]
    exact (e.isCompact_preimage.mpr hK).measure_lt_top
  · intro a b f hf
    have hL : Measurable (fun x : N × M => f (a * φ b x.1, b * x.2)) :=
      hf.comp (show Continuous (fun x : N × M => (a * φ b x.1, b * x.2)) by
        fun_prop).measurable
    rw [splitInt _ hL, splitInt f hf]
    refine Eq.trans ?_ (lintegral_mul_left_eq_self
      (fun m => ∫⁻ n, f (φ m n, m) ∂μN) b)
    refine lintegral_congr fun m => ?_
    -- Pull the left multiplier back through the automorphism of this fiber.
    have h := lintegral_mul_left_eq_self (μ := μN)
      (fun n => f (φ (b * m) n, b * m)) ((φ (b * m)).symm a)
    simpa only [← hmul, map_mul, ContinuousMulEquiv.apply_symm_apply] using h
  · intro f hf
    rw [splitInt f hf]
    exact lintegral_congr fun m => haarChangeInv μN (φ m) (fun n => f (n, m))
  · intro b f hf
    have hg : Measurable (fun m => ∫⁻ n, f (n, m) ∂μN) :=
      Measurable.lintegral_prod_left (f := fun n m => f (n, m)) hf
    rw [← lintegral_const_mul _ hg]
    refine Eq.trans ?_ (lintegral_mul_left_eq_self
      (fun m => (δ b : ENNReal)⁻¹ * ∫⁻ n, f (n, m) ∂μN) b)
    exact lintegral_congr fun m => haarChangeInv μN (φ b) (fun n => f (n, b * m))
  · intro hright Δ hΔ a b f hf
    have hR : Measurable (fun x : N × M => f (x.1 * φ x.2 a, x.2 * b)) := by
      have ha : Continuous (fun x : N × M => φ x.2 a) :=
        hc.comp (continuous_snd.prodMk continuous_const)
      exact hf.comp ((continuous_fst.mul ha).prodMk
        (continuous_snd.mul continuous_const)).measurable
    -- Keep the inner integral in mn coordinates to obtain measurability directly.
    let G : M → ENNReal := fun m => ∫⁻ n, f (φ m n, m) ∂μN
    have hG : Measurable G :=
      Measurable.lintegral_prod_right (f := fun m n => f (φ m n, m)) (hf.comp hT)
    rw [splitInt _ hR, splitInt f hf, ENNReal.coe_mul, mul_assoc]
    change _ = (δ b : ENNReal) * ((Δ b : ENNReal) * ∫⁻ m, G m ∂μM)
    rw [← hΔ b G hG, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_congr fun m => ?_
    -- Right invariance removes a; changing variables by φ b supplies δ b.
    refine (show (∫⁻ n, f (φ m n * φ m a, m * b) ∂μN) =
        ∫⁻ n, f (φ m n, m * b) ∂μN from ?_).trans ?_
    · simpa only [map_mul] using
        (lintegral_mul_right_eq_self (μ := μN) (fun n => f (φ m n, m * b)) a)
    · simpa only [G, δ, hmul] using (haarChange μN (φ b) (fun n => f (φ m n, m * b))).symm
