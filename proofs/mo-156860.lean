import OMAStatements.S_mo_156860

/-!
# Counterexample to non-asymptotic Cramér bound for convex Borel sets (MO 156860)

Let `E := ℕ → ℝ` with the product topology (a real Polish topological vector space), let
`φ t k := t ^ k` be the moment curve, let `μ₀ := volume.restrict (Set.Icc (0 : ℝ) 1)`, and let
`μ := Measure.map φ μ₀`. Define `Γ` to be the countable union over `m : ℕ` of all convex
combinations of `m + 1` points on `φ '' Set.Icc (0 : ℝ) 1`.

Each summand is the continuous image of a compact subset of a finite-dimensional space into a
Hausdorff space, hence compact and Borel measurable, so `Γ` is convex and measurable, and
`φ '' Set.Icc (0 : ℝ) 1 ⊆ Γ`, whence `μ Γ = 1`. On the other hand, for every
`x = ∑ i, c i • φ (t i) ∈ Γ`, testing the rate function against the continuous linear functional
induced by `-B * ∏ i, (X - t i)^2` gives value `0` at `x` while pushing `logMGF μ` below `-R`
for arbitrarily large `R : ℝ`, so `rate μ x = ⊤` on all of `Γ`. At `n = 1` the left-hand side of
the bound is `1` while the right-hand side is `EReal.exp ⊥ = 0`.
-/

open MeasureTheory

namespace OMA.P_mo_156860

private abbrev E := ℕ → ℝ

private def φ (t : ℝ) : E := fun k => t ^ k

private lemma continuous_φ : Continuous φ :=
  continuous_pi fun k => continuous_pow k

private noncomputable def μ₀ : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_μ₀ : IsProbabilityMeasure μ₀ :=
  ⟨by simp [μ₀, Real.volume_Icc]⟩

private noncomputable def μ : Measure E :=
  Measure.map φ μ₀

private lemma isProbabilityMeasure_μ : IsProbabilityMeasure μ := by
  have := isProbabilityMeasure_μ₀
  exact Measure.isProbabilityMeasure_map continuous_φ.aemeasurable

private def simplex (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  {c | (∀ i, 0 ≤ c i) ∧ ∑ i, c i = 1}

private def box (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1

private def comb (m : ℕ) (p : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) : E :=
  ∑ i, p.1 i • φ (p.2 i)

private def Γ : Set E :=
  ⋃ m : ℕ, comb m '' (simplex m ×ˢ box m)

private lemma isCompact_simplex (m : ℕ) : IsCompact (simplex m) := by
  have hsub : simplex m ⊆ box m := by
    intro c hc i _
    refine ⟨hc.1 i, ?_⟩
    rw [← hc.2]
    exact Finset.single_le_sum (fun j _ => hc.1 j) (Finset.mem_univ i)
  have hclosed : IsClosed (simplex m) := by
    have h1 : IsClosed (⋂ i : Fin (m + 1), {c : Fin (m + 1) → ℝ | 0 ≤ c i}) :=
      isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {c : Fin (m + 1) → ℝ | ∑ i, c i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have hset : simplex m =
        (⋂ i : Fin (m + 1), {c : Fin (m + 1) → ℝ | 0 ≤ c i}) ∩ {c | ∑ i, c i = 1} := by
      ext c
      simp [simplex]
    rw [hset]
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

private lemma measurableSet_Γ : MeasurableSet Γ := by
  refine MeasurableSet.iUnion fun m => ?_
  have hcomp : IsCompact (simplex m ×ˢ box m) :=
    (isCompact_simplex m).prod (isCompact_univ_pi fun _ => isCompact_Icc)
  have hcont : Continuous (comb m) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (continuous_apply i).fst'.smul (continuous_φ.comp (continuous_apply i).snd')
  exact (hcomp.image hcont).isClosed.measurableSet

private lemma convex_Γ : Convex ℝ Γ := by
  refine convex_iff_forall_pos.mpr ?_
  rintro x hx y hy a b ha hb hab
  rcases Set.mem_iUnion.mp hx with ⟨m₁, ⟨c₁, t₁⟩, ⟨hc₁, ht₁⟩, rfl⟩
  rcases Set.mem_iUnion.mp hy with ⟨m₂, ⟨c₂, t₂⟩, ⟨hc₂, ht₂⟩, rfl⟩
  let e : Fin (m₁ + 1) ⊕ Fin (m₂ + 1) ≃ Fin ((m₁ + m₂ + 1) + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let c : Fin ((m₁ + m₂ + 1) + 1) → ℝ :=
    fun k => Sum.elim (fun i => a * c₁ i) (fun j => b * c₂ j) (e.symm k)
  let t : Fin ((m₁ + m₂ + 1) + 1) → ℝ :=
    fun k => Sum.elim t₁ t₂ (e.symm k)
  have hc : c ∈ simplex (m₁ + m₂ + 1) := by
    refine ⟨fun k => ?_, ?_⟩
    · cases h : e.symm k with
      | inl i => simp [c, h]; exact mul_nonneg ha.le (hc₁.1 i)
      | inr j => simp [c, h]; exact mul_nonneg hb.le (hc₂.1 j)
    · change ∑ k, Sum.elim (fun i => a * c₁ i) (fun j => b * c₂ j) (e.symm k) = 1
      rw [Equiv.sum_comp e.symm (fun u => Sum.elim (fun i => a * c₁ i) (fun j => b * c₂ j) u)]
      rw [Fintype.sum_sum_type]
      simp [← Finset.mul_sum, hc₁.2, hc₂.2, hab]
  have ht : t ∈ box (m₁ + m₂ + 1) := by
    intro k _
    cases h : e.symm k with
    | inl i => simp [t, h]; exact ht₁ i (Set.mem_univ i)
    | inr j => simp [t, h]; exact ht₂ j (Set.mem_univ j)
  refine Set.mem_iUnion.mpr ⟨m₁ + m₂ + 1, ⟨c, t⟩, ⟨hc, ht⟩, ?_⟩
  change ∑ k, Sum.elim (fun i => a * c₁ i) (fun j => b * c₂ j) (e.symm k) •
      φ (Sum.elim t₁ t₂ (e.symm k)) =
    a • ∑ i, c₁ i • φ (t₁ i) + b • ∑ j, c₂ j • φ (t₂ j)
  rw [Equiv.sum_comp e.symm (fun u => Sum.elim (fun i => a * c₁ i) (fun j => b * c₂ j) u •
    φ (Sum.elim t₁ t₂ u))]
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, mul_smul, Finset.smul_sum]

private lemma image_Icc_subset_Γ : φ '' Set.Icc (0 : ℝ) 1 ⊆ Γ := by
  rintro _ ⟨t, ht, rfl⟩
  refine Set.mem_iUnion.mpr ⟨0, ⟨fun _ => 1, fun _ => t⟩, ⟨⟨fun _ => zero_le_one, by simp⟩,
    fun _ _ => ht⟩, ?_⟩
  simp [comb]

private lemma mu_Γ_eq_one : μ Γ = 1 := by
  have := isProbabilityMeasure_μ
  refine le_antisymm (prob_le_one) ?_
  calc
    (1 : ENNReal) = μ₀ (Set.Icc (0 : ℝ) 1) := by simp [μ₀, Real.volume_Icc]
    _ ≤ μ₀ (φ ⁻¹' Γ) := measure_mono (Set.image_subset_iff.mp image_Icc_subset_Γ)
    _ = μ Γ := (Measure.map_apply continuous_φ.measurable measurableSet_Γ).symm

private noncomputable def polyCLM (P : Polynomial ℝ) : E →L[ℝ] ℝ :=
  P.sum fun k a => a • ContinuousLinearMap.proj (R := ℝ) (ι := ℕ) (φ := fun _ => ℝ) k

private lemma polyCLM_φ (P : Polynomial ℝ) (s : ℝ) : polyCLM P (φ s) = P.eval s := by
  unfold polyCLM
  change (∑ k ∈ P.support, P.coeff k •
    ContinuousLinearMap.proj (R := ℝ) (ι := ℕ) (φ := fun _ => ℝ) k) (φ s) = P.eval s
  rw [sum_apply]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, φ]
  rw [Polynomial.eval_eq_sum]
  rfl

private lemma rate_eq_top {x : E} (hx : x ∈ Γ) : OMA.S_mo_156860.rate μ x = ⊤ := by
  rcases Set.mem_iUnion.mp hx with ⟨m, ⟨c, t⟩, ⟨_, _⟩, rfl⟩
  have hR : ∀ R : ℝ, (R : EReal) ≤ OMA.S_mo_156860.rate μ (comb m (c, t)) := by
    intro R
    let r : ℝ := max R 0
    let δ : ℝ := Real.exp (-r)
    have hδ_pos : 0 < δ := Real.exp_pos _
    have hδ_le : δ ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right R 0))
    let ε : ℝ := δ / (4 * ((m : ℝ) + 1))
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hε_pos : 0 < ε := by positivity
    let B : ℝ := (-Real.log (δ / 2)) / (ε ^ (2 * (m + 1)))
    have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
    have hδ2_lt_one : δ / 2 < 1 := by linarith
    have hB_nonneg : 0 ≤ B := by
      have hlog : Real.log (δ / 2) < 0 := Real.log_neg hδ2_pos hδ2_lt_one
      exact div_nonneg (neg_nonneg.mpr hlog.le) (pow_nonneg hε_pos.le _)
    have hexpB : Real.exp (-B * ε ^ (2 * (m + 1))) = δ / 2 := by
      have hne : ε ^ (2 * (m + 1)) ≠ 0 := pow_ne_zero _ hε_pos.ne'
      have hmul : -B * ε ^ (2 * (m + 1)) = Real.log (δ / 2) := by
        dsimp [B]
        field_simp [hne]
      rw [hmul, Real.exp_log hδ2_pos]
    let Q : Polynomial ℝ := ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (t i)) ^ 2
    let P : Polynomial ℝ := (-B) • Q
    let l : E →L[ℝ] ℝ := polyCLM P
    have hQ_eval : ∀ s : ℝ, Q.eval s = ∏ i : Fin (m + 1), (s - t i) ^ 2 := by
      intro s
      simp [Q, Polynomial.eval_prod]
    have hQ_nonneg : ∀ s : ℝ, 0 ≤ Q.eval s := by
      intro s
      rw [hQ_eval]
      exact Finset.prod_nonneg fun i _ => sq_nonneg _
    have hl_zero : l (comb m (c, t)) = 0 := by
      dsimp [l, comb]
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul, polyCLM_φ]
      have hQi : Q.eval (t i) = 0 := by
        rw [hQ_eval]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simp [P, hQi]
    let U : Set ℝ := ⋃ i : Fin (m + 1), Set.Ioo (t i - ε) (t i + ε)
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun _ => isOpen_Ioo.measurableSet
    have hpt : ∀ s : ℝ, ENNReal.ofReal (Real.exp (P.eval s)) ≤
        U.indicator (fun _ => (1 : ENNReal)) s + ENNReal.ofReal (δ / 2) := by
      intro s
      by_cases hs : s ∈ U
      · rw [Set.indicator_of_mem hs]
        have hP_nonpos : P.eval s ≤ 0 := by
          simp only [P, Polynomial.eval_smul, smul_eq_mul]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB_nonneg) (hQ_nonneg s)
        calc
          ENNReal.ofReal (Real.exp (P.eval s)) ≤ ENNReal.ofReal 1 :=
            ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr hP_nonpos)
          _ = 1 := ENNReal.ofReal_one
          _ ≤ 1 + ENNReal.ofReal (δ / 2) := le_self_add
      · rw [Set.indicator_of_notMem hs]
        simp only [zero_add]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← hexpB]
        refine Real.exp_le_exp.mpr ?_
        simp only [P, Polynomial.eval_smul, smul_eq_mul]
        refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.mpr hB_nonneg)
        rw [hQ_eval]
        have hsq : ∀ i : Fin (m + 1), ε ^ 2 ≤ (s - t i) ^ 2 := by
          intro i
          have hni : s ∉ Set.Ioo (t i - ε) (t i + ε) := fun h =>
            hs (Set.mem_iUnion.mpr ⟨i, h⟩)
          have habs : ε ≤ |s - t i| := by
            rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hni
            rcases hni with h | h
            · rw [abs_of_nonpos (by linarith)]
              linarith
            · rw [abs_of_nonneg (by linarith)]
              linarith
          calc
            ε ^ 2 ≤ |s - t i| ^ 2 := by nlinarith
            _ = (s - t i) ^ 2 := sq_abs _
        calc
          ε ^ (2 * (m + 1)) = (ε ^ 2) ^ (m + 1) := by rw [← pow_mul]
          _ = ∏ _ : Fin (m + 1), ε ^ 2 := by simp
          _ ≤ ∏ i : Fin (m + 1), (s - t i) ^ 2 :=
            Finset.prod_le_prod (fun _ _ => sq_nonneg ε) fun i _ => hsq i
    have hμ_int : ∫⁻ y, ENNReal.ofReal (Real.exp (l y)) ∂μ ≤ ENNReal.ofReal δ := by
      have hm_meas : Measurable fun y : E => ENNReal.ofReal (Real.exp (l y)) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp l.continuous).measurable
      have hmap : ∫⁻ y, ENNReal.ofReal (Real.exp (l y)) ∂μ =
          ∫⁻ s, ENNReal.ofReal (Real.exp (P.eval s)) ∂μ₀ := by
        rw [μ, lintegral_map hm_meas continuous_φ.measurable]
        refine lintegral_congr fun s => ?_
        rw [polyCLM_φ]
      rw [hmap]
      have h1 : ∫⁻ s, ENNReal.ofReal (Real.exp (P.eval s)) ∂μ₀ ≤
          ∫⁻ s, (U.indicator (fun _ => (1 : ENNReal)) s + ENNReal.ofReal (δ / 2)) ∂μ₀ :=
        lintegral_mono hpt
      have h2 : ∫⁻ s, (U.indicator (fun _ => (1 : ENNReal)) s + ENNReal.ofReal (δ / 2)) ∂μ₀ =
          (∫⁻ s, U.indicator (fun _ => (1 : ENNReal)) s ∂μ₀) +
            ∫⁻ _, ENNReal.ofReal (δ / 2) ∂μ₀ :=
        lintegral_add_left (measurable_const.indicator hU_meas) _
      have h3 : ∫⁻ s, U.indicator (fun _ => (1 : ENNReal)) s ∂μ₀ = μ₀ U := by
        rw [lintegral_indicator hU_meas, lintegral_const, one_mul, Measure.restrict_apply_univ]
      have h4 : μ₀ U ≤ ENNReal.ofReal (δ / 2) := by
        calc
          μ₀ U = volume (U ∩ Set.Icc (0 : ℝ) 1) :=
            Measure.restrict_apply hU_meas
          _ ≤ volume U := measure_mono Set.inter_subset_left
          _ ≤ ∑ i : Fin (m + 1), volume (Set.Ioo (t i - ε) (t i + ε)) :=
            measure_iUnion_fintype_le volume _
          _ = ∑ _ : Fin (m + 1), ENNReal.ofReal (2 * ε) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.volume_Ioo]
            congr 1
            ring
          _ = ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (2 * ε) := by simp
          _ = ENNReal.ofReal ((m : ℝ) + 1) * ENNReal.ofReal (2 * ε) := by
            norm_cast
          _ = ENNReal.ofReal (((m : ℝ) + 1) * (2 * ε)) := by
            rw [← ENNReal.ofReal_mul hm_pos.le]
          _ = ENNReal.ofReal (δ / 2) := by
            congr 1
            dsimp [ε]
            field_simp
            ring
      have h5 : ∫⁻ _, ENNReal.ofReal (δ / 2) ∂μ₀ = ENNReal.ofReal (δ / 2) := by
        have := isProbabilityMeasure_μ₀
        simp
      have hsum : ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hδ2_pos.le hδ2_pos.le]
        congr 1
        ring
      calc
        ∫⁻ s, ENNReal.ofReal (Real.exp (P.eval s)) ∂μ₀
            ≤ _ := h1
        _ = (∫⁻ s, U.indicator (fun _ => (1 : ENNReal)) s ∂μ₀) +
              ∫⁻ _, ENNReal.ofReal (δ / 2) ∂μ₀ := h2
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
              add_le_add (h3 ▸ h4) h5.le
        _ = ENNReal.ofReal δ := hsum
    have hlogMGF : OMA.S_mo_156860.logMGF μ l ≤ ((-r : ℝ) : EReal) := by
      unfold OMA.S_mo_156860.logMGF
      calc
        ENNReal.log (∫⁻ y, ENNReal.ofReal (Real.exp (l y)) ∂μ)
            ≤ ENNReal.log (ENNReal.ofReal δ) := by gcongr
        _ = (Real.log δ : EReal) := ENNReal.log_ofReal_of_pos hδ_pos
        _ = ((-r : ℝ) : EReal) := by simp [δ]
    have hle : (r : EReal) ≤ OMA.S_mo_156860.rate μ (comb m (c, t)) := by
      have hsub : (r : EReal) ≤ ((l (comb m (c, t)) : ℝ) : EReal) - OMA.S_mo_156860.logMGF μ l := by
        rw [hl_zero]
        have hneg : ((r : ℝ) : EReal) ≤ -OMA.S_mo_156860.logMGF μ l := by
          have h1 := EReal.neg_le_neg_iff.mpr hlogMGF
          simpa using h1
        simpa [sub_eq_add_neg] using hneg
      exact hsub.trans (le_iSup (fun f : E →L[ℝ] ℝ =>
        ((f (comb m (c, t)) : ℝ) : EReal) - OMA.S_mo_156860.logMGF μ f) l)
    exact (EReal.coe_le_coe_iff.mpr (le_max_left R 0)).trans hle
  cases ha : OMA.S_mo_156860.rate μ (comb m (c, t)) using EReal.rec with
  | bot =>
      have h0 := hR 0
      rw [ha] at h0
      exact absurd h0 (by simp)
  | coe a =>
      have h1 := hR (a + 1)
      rw [ha, EReal.coe_le_coe_iff] at h1
      linarith
  | top => rfl

end OMA.P_mo_156860

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156860.main) := by
  intro hmain
  have := OMA.P_mo_156860.isProbabilityMeasure_μ
  have hbound := hmain (ℕ → ℝ) OMA.P_mo_156860.μ OMA.P_mo_156860.Γ
    OMA.P_mo_156860.convex_Γ OMA.P_mo_156860.measurableSet_Γ 1 Nat.one_pos
  have hset : {x : Fin 1 → (ℕ → ℝ) | (((1 : ℕ) : ℝ)⁻¹ • ∑ i, x i) ∈ OMA.P_mo_156860.Γ} =
      Set.univ.pi (fun _ : Fin 1 => OMA.P_mo_156860.Γ) := by
    ext x
    simp [Fin.forall_fin_one]
  have hlhs : Measure.pi (fun _ : Fin 1 => OMA.P_mo_156860.μ)
      {x | (((1 : ℕ) : ℝ)⁻¹ • ∑ i, x i) ∈ OMA.P_mo_156860.Γ} = 1 := by
    rw [hset, Measure.pi_pi]
    simp [OMA.P_mo_156860.mu_Γ_eq_one]
  have hinf : (⨅ x ∈ OMA.P_mo_156860.Γ, OMA.S_mo_156860.rate OMA.P_mo_156860.μ x) = ⊤ := by
    refine iInf_eq_top.mpr fun x => iInf_eq_top.mpr fun hx => OMA.P_mo_156860.rate_eq_top hx
  rw [hlhs, hinf] at hbound
  simp at hbound
