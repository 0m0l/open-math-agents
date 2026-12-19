import OMAStatements.S_mo_299381

/-!
# Proof of MathOverflow 299381: Continuity of Hyperbolic Subbundles for Flows

Given a `C^1` flow `Φ : ℝ × E → E` on a finite-dimensional real normed space `E` and a compact
`Φ`-invariant set `Λ ⊆ E` with nonvanishing velocity `flowVec Φ x ≠ 0` and an invariant splitting
`E = ℝ · flowVec Φ x ⊕ Es x ⊕ Eu x` satisfying uniform forward exponential decay on `Es` and
uniform backward exponential decay on `Eu`:
1. Differentiating the flow law gives the cocycle identity, invertibility of `flowDeriv Φ t x`,
   and invariance of the flow velocity `flowDeriv Φ t x (flowVec Φ x) = flowVec Φ (Φ (t, x))`.
2. On nonempty compact `Λ`, `‖flowVec Φ x‖` is bounded away from `0` and above, so `Es x` and
   `Eu x` are characterized by uniform forward / backward exponential decay bounds.
3. A compactness-by-contradiction argument yields uniform operator bounds for the pointwise
   splitting projections on `Λ`.
4. Compactness plus uniqueness of the splitting yields pointwise continuity of the projections
   on `Λ`, upgraded to operator-norm continuity via a finite basis of `E`.
5. For `‖P y - P x‖ < 1`, restricting `P y` gives an injective linear map `Es x →ₗ[ℝ] Es y` (and
   symmetrically `Es y →ₗ[ℝ] Es x`), yielding local constancy of `finrank ℝ (Es x)` and
   `finrank ℝ (Eu x)`.
-/

open Metric Filter
open scoped Topology

namespace MO299381

private lemma flow_differentiable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ) : Differentiable ℝ Φ :=
  hΦ_cd.differentiable (by norm_num)

private lemma flow_continuous_fderiv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ) : Continuous (fderiv ℝ Φ) :=
  hΦ_cd.continuous_fderiv (by norm_num)

private lemma flowDeriv_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ) (t : ℝ) (x : E) :
    OMA.S_mo_299381.flowDeriv Φ t x =
      (fderiv ℝ Φ (t, x)).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) := by
  have hf : HasFDerivAt Φ (fderiv ℝ Φ (t, x)) (t, x) :=
    (flow_differentiable hΦ_cd (t, x)).hasFDerivAt
  have hg : HasFDerivAt (fun y : E => (t, y))
      ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (hf.comp x hg).fderiv

private lemma flowVec_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ) (x : E) :
    OMA.S_mo_299381.flowVec Φ x = fderiv ℝ Φ (0, x) (1, 0) := by
  have hf : HasFDerivAt Φ (fderiv ℝ Φ (0, x)) (0, x) :=
    (flow_differentiable hΦ_cd (0, x)).hasFDerivAt
  have hg : HasDerivAt (fun s : ℝ => (s, x)) (1, (0 : E)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) x)
  exact (hf.comp_hasDerivAt 0 hg).deriv

private lemma continuous_flowDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ) :
    Continuous (fun p : ℝ × E => OMA.S_mo_299381.flowDeriv Φ p.1 p.2) := by
  have hc : Continuous (fun p : ℝ × E =>
      (fderiv ℝ Φ p).comp ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E))) :=
    ((ContinuousLinearMap.compL ℝ E (ℝ × E) E).continuous.comp
      (flow_continuous_fderiv hΦ_cd)).clm_apply continuous_const
  refine hc.congr fun p => (flowDeriv_eq hΦ_cd p.1 p.2).symm

private lemma continuous_flowVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ) :
    Continuous (OMA.S_mo_299381.flowVec Φ) := by
  have hc : Continuous (fun x : E => fderiv ℝ Φ (0, x) (1, 0)) :=
    ((flow_continuous_fderiv hΦ_cd).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  refine hc.congr fun x => (flowVec_eq hΦ_cd x).symm

private lemma flowDeriv_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (s t : ℝ) (x : E) :
    OMA.S_mo_299381.flowDeriv Φ (s + t) x =
      (OMA.S_mo_299381.flowDeriv Φ s (Φ (t, x))).comp (OMA.S_mo_299381.flowDeriv Φ t x) := by
  have hd : ∀ r : ℝ, Differentiable ℝ (fun y : E => Φ (r, y)) := fun r y =>
    (flow_differentiable hΦ_cd (r, y)).comp y ((differentiableAt_const r).prodMk differentiableAt_id)
  have hfun : (fun y : E => Φ (s + t, y)) = (fun z => Φ (s, z)) ∘ (fun y => Φ (t, y)) := by
    ext y; exact hΦ_add s t y
  dsimp [OMA.S_mo_299381.flowDeriv]
  rw [hfun]
  exact fderiv_comp x (hd s (Φ (t, x))) (hd t x)

private lemma flowDeriv_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : ℝ × E → E) (hΦ_zero : ∀ x, Φ (0, x) = x) (x : E) :
    OMA.S_mo_299381.flowDeriv Φ 0 x = ContinuousLinearMap.id ℝ E := by
  have hfun : (fun y : E => Φ (0, y)) = id := by ext y; exact hΦ_zero y
  dsimp [OMA.S_mo_299381.flowDeriv]
  rw [hfun]
  exact fderiv_id

private lemma flowDeriv_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x) (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (t : ℝ) (x : E) (v : E) :
    OMA.S_mo_299381.flowDeriv Φ (-t) (Φ (t, x)) (OMA.S_mo_299381.flowDeriv Φ t x v) = v := by
  have h := congrArg (fun f : E →L[ℝ] E => f v) (flowDeriv_comp hΦ_cd hΦ_add (-t) t x)
  rw [neg_add_cancel, flowDeriv_zero Φ hΦ_zero] at h
  exact h.symm

private lemma flowDeriv_flowVec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x) (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    (t : ℝ) (x : E) :
    OMA.S_mo_299381.flowDeriv Φ t x (OMA.S_mo_299381.flowVec Φ x) =
      OMA.S_mo_299381.flowVec Φ (Φ (t, x)) := by
  have hd_t : HasFDerivAt (fun y : E => Φ (t, y))
      (OMA.S_mo_299381.flowDeriv Φ t (Φ (0, x))) (Φ (0, x)) :=
    ((flow_differentiable hΦ_cd (t, Φ (0, x))).comp (Φ (0, x))
      ((differentiableAt_const t).prodMk differentiableAt_id)).hasFDerivAt
  have hd_s : HasDerivAt (fun s : ℝ => Φ (s, x)) (OMA.S_mo_299381.flowVec Φ x) 0 :=
    ((flow_differentiable hΦ_cd ((0 : ℝ), x)).comp (0 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const x))).hasDerivAt
  have h1 : HasDerivAt (fun s : ℝ => Φ (t, Φ (s, x)))
      (OMA.S_mo_299381.flowDeriv Φ t x (OMA.S_mo_299381.flowVec Φ x)) 0 := by
    simpa [Function.comp_def, hΦ_zero x] using hd_t.comp_hasDerivAt 0 hd_s
  have h2 : HasDerivAt (fun s : ℝ => Φ (s, Φ (t, x)))
      (OMA.S_mo_299381.flowVec Φ (Φ (t, x))) 0 :=
    ((flow_differentiable hΦ_cd ((0 : ℝ), Φ (t, x))).comp (0 : ℝ)
      (differentiableAt_id.prodMk (differentiableAt_const (Φ (t, x))))).hasDerivAt
  have heq : (fun s : ℝ => Φ (t, Φ (s, x))) = (fun s : ℝ => Φ (s, Φ (t, x))) := by
    ext s
    rw [← hΦ_add t s x, add_comm t s, hΦ_add s t x]
  rw [heq] at h1
  exact h1.unique h2

private lemma split_isCompl_pairs {E : Type} [AddCommGroup E] [Module ℝ E]
    {E0 E1 E2 : Submodule ℝ E}
    (h_top : (E0 ⊔ E1) ⊔ E2 = ⊤)
    (h_d0 : Disjoint E0 (E1 ⊔ E2))
    (h_d12 : Disjoint E1 E2) :
    IsCompl E0 (E1 ⊔ E2) ∧ IsCompl E1 (E0 ⊔ E2) ∧ IsCompl E2 (E0 ⊔ E1) := by
  have hd01_2 : Disjoint (E0 ⊔ E1) E2 := by
    rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro z hz
    rcases hz with ⟨hz01, hz2⟩
    rcases Submodule.mem_sup.mp hz01 with ⟨a, ha, b, hb, rfl⟩
    have ha_in : a ∈ E1 ⊔ E2 := by
      have : a = (a + b) - b := by abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_right hz2) (Submodule.mem_sup_left hb)
    have ha0 : a = 0 := by
      have : a ∈ E0 ⊓ (E1 ⊔ E2) := ⟨ha, ha_in⟩
      rwa [h_d0.eq_bot, Submodule.mem_bot] at this
    subst ha0
    rw [zero_add] at hz2 ⊢
    have hb0 : b ∈ E1 ⊓ E2 := ⟨hb, hz2⟩
    rwa [h_d12.eq_bot, Submodule.mem_bot] at hb0
  have hd1_02 : Disjoint E1 (E0 ⊔ E2) := by
    rw [disjoint_iff]
    refine le_antisymm ?_ bot_le
    intro z hz
    rcases hz with ⟨hz1, hz02⟩
    rcases Submodule.mem_sup.mp hz02 with ⟨a, ha, c, hc, hac⟩
    have ha_in : a ∈ E1 ⊔ E2 := by
      have : a = z - c := by rw [← hac]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left hz1) (Submodule.mem_sup_right hc)
    have ha0 : a = 0 := by
      have : a ∈ E0 ⊓ (E1 ⊔ E2) := ⟨ha, ha_in⟩
      rwa [h_d0.eq_bot, Submodule.mem_bot] at this
    subst ha0
    rw [zero_add] at hac
    rw [← hac] at hz1
    have hc0 : c ∈ E1 ⊓ E2 := ⟨hz1, hc⟩
    rw [h_d12.eq_bot, Submodule.mem_bot] at hc0
    rw [← hac, hc0]
    exact Submodule.zero_mem _
  refine ⟨?_, ?_, ?_⟩
  · exact isCompl_iff.mpr ⟨h_d0, codisjoint_iff.mpr (by rw [← sup_assoc, h_top])⟩
  · refine isCompl_iff.mpr ⟨hd1_02, codisjoint_iff.mpr ?_⟩
    rw [← sup_assoc, sup_comm E1 E0, h_top]
  · exact (isCompl_iff.mpr ⟨hd01_2, codisjoint_iff.mpr h_top⟩).symm

private lemma split_unique {E : Type} [AddCommGroup E] [Module ℝ E]
    {E0 E1 E2 : Submodule ℝ E}
    (h_d0 : Disjoint E0 (E1 ⊔ E2)) (h_d12 : Disjoint E1 E2)
    {a a' b b' c c' : E}
    (ha : a ∈ E0) (ha' : a' ∈ E0) (hb : b ∈ E1) (hb' : b' ∈ E1) (hc : c ∈ E2) (hc' : c' ∈ E2)
    (heq : a + b + c = a' + b' + c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h0 : a - a' ∈ E0 ⊓ (E1 ⊔ E2) := by
    refine ⟨Submodule.sub_mem E0 ha ha', ?_⟩
    have hdiff : a - a' = (b' - b) + (c' - c) := by
      calc a - a' = (a + b + c) - a' - b - c := by abel
        _ = (a' + b' + c') - a' - b - c := by rw [heq]
        _ = (b' - b) + (c' - c) := by abel
    rw [hdiff]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sub_mem E1 hb' hb))
      (Submodule.mem_sup_right (Submodule.sub_mem E2 hc' hc))
  rw [h_d0.eq_bot, Submodule.mem_bot] at h0
  have ha_eq : a = a' := sub_eq_zero.mp h0
  subst ha_eq
  have hbc : b - b' ∈ E1 ⊓ E2 := by
    refine ⟨Submodule.sub_mem E1 hb hb', ?_⟩
    have hdiff : b - b' = c' - c := by
      calc b - b' = (a + b + c) - a - b' - c := by abel
        _ = (a + b' + c') - a - b' - c := by rw [heq]
        _ = c' - c := by abel
    rw [hdiff]
    exact Submodule.sub_mem E2 hc' hc
  rw [h_d12.eq_bot, Submodule.mem_bot] at hbc
  have hb_eq : b = b' := sub_eq_zero.mp hbc
  subst hb_eq
  have hc_eq : c = c' := by
    calc c = (a + b + c) - a - b := by abel
      _ = (a + b + c') - a - b := by rw [heq]
      _ = c' := by abel
  exact ⟨rfl, rfl, hc_eq⟩

private noncomputable def clmProj {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hUV : IsCompl U V) : E →L[ℝ] E :=
  let L := U.subtype.comp (U.projectionOnto V hUV)
  ⟨L, L.continuous_of_finiteDimensional⟩

private lemma clmProj_mem {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hUV : IsCompl U V) (v : E) :
    clmProj U V hUV v ∈ U :=
  (U.projectionOnto V hUV v).2

private lemma clmProj_of_mem_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hUV : IsCompl U V) {v : E} (hv : v ∈ U) :
    clmProj U V hUV v = v := by
  change ((U.projectionOnto V hUV v : U) : E) = v
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hUV ⟨v, hv⟩)

private lemma clmProj_of_mem_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U V : Submodule ℝ E) (hUV : IsCompl U V) {v : E} (hv : v ∈ V) :
    clmProj U V hUV v = 0 := by
  change ((U.projectionOnto V hUV v : U) : E) = 0
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_right hUV ⟨v, hv⟩)

private lemma clmProj_sum_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {E0 E1 E2 : Submodule ℝ E}
    (h_top : (E0 ⊔ E1) ⊔ E2 = ⊤) (h_d0 : Disjoint E0 (E1 ⊔ E2)) (h_d12 : Disjoint E1 E2)
    (v : E) :
    let hs := split_isCompl_pairs h_top h_d0 h_d12
    clmProj E0 (E1 ⊔ E2) hs.1 v + clmProj E1 (E0 ⊔ E2) hs.2.1 v +
      clmProj E2 (E0 ⊔ E1) hs.2.2 v = v := by
  intro hs
  have hv_top : v ∈ (E0 ⊔ E1) ⊔ E2 := by rw [h_top]; trivial
  rcases Submodule.mem_sup.mp hv_top with ⟨w, hw, c, hc, hwc⟩
  rcases Submodule.mem_sup.mp hw with ⟨a, ha, b, hb, hab⟩
  have hv_eq : v = a + b + c := by rw [← hwc, ← hab]
  have h0 : clmProj E0 (E1 ⊔ E2) hs.1 v = a := by
    rw [hv_eq, add_assoc, map_add, clmProj_of_mem_left E0 (E1 ⊔ E2) hs.1 ha,
      clmProj_of_mem_right E0 (E1 ⊔ E2) hs.1 (Submodule.add_mem _ (Submodule.mem_sup_left hb)
        (Submodule.mem_sup_right hc)), add_zero]
  have h1 : clmProj E1 (E0 ⊔ E2) hs.2.1 v = b := by
    have : v = b + (a + c) := by rw [hv_eq]; abel
    rw [this, map_add, clmProj_of_mem_left E1 (E0 ⊔ E2) hs.2.1 hb,
      clmProj_of_mem_right E1 (E0 ⊔ E2) hs.2.1 (Submodule.add_mem _ (Submodule.mem_sup_left ha)
        (Submodule.mem_sup_right hc)), add_zero]
  have h2 : clmProj E2 (E0 ⊔ E1) hs.2.2 v = c := by
    have : v = (a + b) + c := hv_eq
    rw [this, map_add, clmProj_of_mem_right E2 (E0 ⊔ E1) hs.2.2 (Submodule.add_mem _
        (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)),
      clmProj_of_mem_left E2 (E0 ⊔ E1) hs.2.2 hc, zero_add]
  rw [h0, h1, h2, ← hv_eq]

private lemma exp_decay_contradiction {lam A r : ℝ} (hlam : 0 < lam) (hA : 0 ≤ A) (hr : 0 < r)
    (h : ∀ t : ℝ, 0 ≤ t → r ≤ A * Real.exp (-lam * t)) : False := by
  let t : ℝ := max 0 (Real.log ((A + 1) / r) / lam + 1)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : Real.log ((A + 1) / r) / lam < t :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hlt : -lam * t < -Real.log ((A + 1) / r) := by
    have := mul_lt_mul_of_pos_left ht1 hlam
    rw [mul_div_cancel₀ _ hlam.ne'] at this
    linarith
  have hexp : Real.exp (-lam * t) < r / (A + 1) := by
    have hpos : 0 < (A + 1) / r := div_pos (by linarith) hr
    calc
      Real.exp (-lam * t) < Real.exp (-Real.log ((A + 1) / r)) := Real.exp_lt_exp.mpr hlt
      _ = ((A + 1) / r)⁻¹ := by rw [Real.exp_neg, Real.exp_log hpos]
      _ = r / (A + 1) := inv_div (A + 1) r
  have hbd : A * Real.exp (-lam * t) < r := by
    calc
      A * Real.exp (-lam * t) ≤ (A + 1) * Real.exp (-lam * t) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < (A + 1) * (r / (A + 1)) := mul_lt_mul_of_pos_left hexp (by linarith)
      _ = r := mul_div_cancel₀ r (by linarith)
  exact not_lt_of_ge (h t ht0) hbd

private lemma span_flowVec_norm_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x) (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    {Λ : Set E} (hΛ_inv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    {δ M : ℝ} (hδ : 0 < δ)
    (hX_bounds : ∀ x ∈ Λ, δ ≤ ‖OMA.S_mo_299381.flowVec Φ x‖ ∧
      ‖OMA.S_mo_299381.flowVec Φ x‖ ≤ M)
    {x : E} (hx : x ∈ Λ) (t : ℝ) {a : E}
    (ha : a ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) :
    ‖OMA.S_mo_299381.flowDeriv Φ t x a‖ ≤ (M / δ) * ‖a‖ ∧
      (δ / M) * ‖a‖ ≤ ‖OMA.S_mo_299381.flowDeriv Φ t x a‖ := by
  rcases Submodule.mem_span_singleton.mp ha with ⟨c, rfl⟩
  have hx' := hX_bounds x hx
  have htx' := hX_bounds (Φ (t, x)) (hΛ_inv t x hx)
  have hM : 0 < M := lt_of_lt_of_le hδ (le_trans hx'.1 hx'.2)
  rw [map_smul, flowDeriv_flowVec hΦ_cd hΦ_zero hΦ_add, norm_smul, norm_smul, Real.norm_eq_abs]
  constructor
  · calc
      |c| * ‖OMA.S_mo_299381.flowVec Φ (Φ (t, x))‖ ≤ |c| * M :=
        mul_le_mul_of_nonneg_left htx'.2 (abs_nonneg c)
      _ = (M / δ) * (|c| * δ) := by field_simp [hδ.ne']
      _ ≤ (M / δ) * (|c| * ‖OMA.S_mo_299381.flowVec Φ x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx'.1 (abs_nonneg c))
          (div_nonneg hM.le hδ.le)
  · calc
      (δ / M) * (|c| * ‖OMA.S_mo_299381.flowVec Φ x‖) ≤ (δ / M) * (|c| * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx'.2 (abs_nonneg c))
          (div_nonneg hδ.le hM.le)
      _ = |c| * δ := by field_simp [hM.ne']
      _ ≤ |c| * ‖OMA.S_mo_299381.flowVec Φ (Φ (t, x))‖ :=
        mul_le_mul_of_nonneg_left htx'.1 (abs_nonneg c)

private lemma mem_Es_of_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x) (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    {Λ : Set E} (hΛ_inv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    {Es Eu : E → Submodule ℝ E}
    (h_span : ∀ x ∈ Λ, (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤)
    (h_d0 : ∀ x ∈ Λ, Disjoint (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x))
    (h_d12 : ∀ x ∈ Λ, Disjoint (Es x) (Eu x))
    (hEu_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Eu x,
      OMA.S_mo_299381.flowDeriv Φ t x v ∈ Eu (Φ (t, x)))
    {C lam δ M : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hδ : 0 < δ)
    (hX_bounds : ∀ x ∈ Λ, δ ≤ ‖OMA.S_mo_299381.flowVec Φ x‖ ∧
      ‖OMA.S_mo_299381.flowVec Φ x‖ ≤ M)
    (hEs_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (hEu_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    {x : E} (hx : x ∈ Λ) {v : E} {K' : ℝ} (hK'_nn : 0 ≤ K')
    (hdec : ∀ t : ℝ, 0 ≤ t → ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ ≤ K' * Real.exp (-lam * t)) :
    v ∈ Es x := by
  let hs := split_isCompl_pairs (h_span x hx) (h_d0 x hx) (h_d12 x hx)
  let a := clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x) hs.1 v
  let b := clmProj (Es x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Eu x) hs.2.1 v
  let c := clmProj (Eu x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) hs.2.2 v
  have ha : a ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} := clmProj_mem _ _ _ v
  have hb : b ∈ Es x := clmProj_mem _ _ _ v
  have hc : c ∈ Eu x := clmProj_mem _ _ _ v
  have hv_sum : a + b + c = v := clmProj_sum_eq (h_span x hx) (h_d0 x hx) (h_d12 x hx) v
  have hM : 0 < M := lt_of_lt_of_le hδ (le_trans (hX_bounds x hx).1 (hX_bounds x hx).2)
  have hc0 : c = 0 := by
    by_contra hne
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
    let A : ℝ := C * (K' + (M / δ) * ‖a‖ + C * ‖b‖)
    have hA_nn : 0 ≤ A :=
      mul_nonneg hC.le (add_nonneg (add_nonneg hK'_nn
        (mul_nonneg (div_nonneg hM.le hδ.le) (norm_nonneg a))) (mul_nonneg hC.le (norm_nonneg b)))
    refine exp_decay_contradiction hlam hA_nn hpos fun t ht => ?_
    have hinv : OMA.S_mo_299381.flowDeriv Φ (-t) (Φ (t, x))
        (OMA.S_mo_299381.flowDeriv Φ t x c) = c :=
      flowDeriv_inv hΦ_cd hΦ_zero hΦ_add t x c
    have h_eu_t : OMA.S_mo_299381.flowDeriv Φ t x c ∈ Eu (Φ (t, x)) :=
      hEu_inv t x hx c hc
    have hc_le := hEu_bound (Φ (t, x)) (hΛ_inv t x hx) t ht _ h_eu_t
    rw [hinv] at hc_le
    have hceq : OMA.S_mo_299381.flowDeriv Φ t x c =
        OMA.S_mo_299381.flowDeriv Φ t x v - OMA.S_mo_299381.flowDeriv Φ t x a -
          OMA.S_mo_299381.flowDeriv Φ t x b := by
      have : c = v - a - b := by rw [← hv_sum]; abel
      rw [this, map_sub, map_sub]
    have hexp1 : Real.exp (-lam * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)
    have h_norm_c : ‖OMA.S_mo_299381.flowDeriv Φ t x c‖ ≤ K' + (M / δ) * ‖a‖ + C * ‖b‖ := by
      rw [hceq]
      have h1 : ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ ≤ K' := by
        calc ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ ≤ K' * Real.exp (-lam * t) := hdec t ht
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hexp1 hK'_nn
        _ = K' := mul_one _
      have h2 := (span_flowVec_norm_bounds hΦ_cd hΦ_zero hΦ_add hΛ_inv hδ hX_bounds hx t ha).1
      have h3 : ‖OMA.S_mo_299381.flowDeriv Φ t x b‖ ≤ C * ‖b‖ := by
        calc ‖OMA.S_mo_299381.flowDeriv Φ t x b‖ ≤ C * Real.exp (-lam * t) * ‖b‖ :=
          hEs_bound x hx t ht b hb
        _ ≤ C * 1 * ‖b‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hC.le) (norm_nonneg b)
        _ = C * ‖b‖ := by ring
      calc
        ‖OMA.S_mo_299381.flowDeriv Φ t x v - OMA.S_mo_299381.flowDeriv Φ t x a -
            OMA.S_mo_299381.flowDeriv Φ t x b‖
            ≤ ‖OMA.S_mo_299381.flowDeriv Φ t x v - OMA.S_mo_299381.flowDeriv Φ t x a‖ +
              ‖OMA.S_mo_299381.flowDeriv Φ t x b‖ := norm_sub_le _ _
        _ ≤ (‖OMA.S_mo_299381.flowDeriv Φ t x v‖ + ‖OMA.S_mo_299381.flowDeriv Φ t x a‖) +
            ‖OMA.S_mo_299381.flowDeriv Φ t x b‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ K' + (M / δ) * ‖a‖ + C * ‖b‖ := by linarith
    calc
      ‖c‖ ≤ C * Real.exp (-lam * t) * ‖OMA.S_mo_299381.flowDeriv Φ t x c‖ := hc_le
      _ ≤ C * Real.exp (-lam * t) * (K' + (M / δ) * ‖a‖ + C * ‖b‖) :=
        mul_le_mul_of_nonneg_left h_norm_c (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = A * Real.exp (-lam * t) := by dsimp [A]; ring
  have ha0 : a = 0 := by
    by_contra hne
    have hpos : 0 < (δ / M) * ‖a‖ := mul_pos (div_pos hδ hM) (norm_pos_iff.mpr hne)
    let A : ℝ := K' + C * ‖b‖
    have hA_nn : 0 ≤ A := add_nonneg hK'_nn (mul_nonneg hC.le (norm_nonneg b))
    refine exp_decay_contradiction hlam hA_nn hpos fun t ht => ?_
    have ha_low := (span_flowVec_norm_bounds hΦ_cd hΦ_zero hΦ_add hΛ_inv hδ hX_bounds hx t ha).2
    have haeq : OMA.S_mo_299381.flowDeriv Φ t x a =
        OMA.S_mo_299381.flowDeriv Φ t x v - OMA.S_mo_299381.flowDeriv Φ t x b := by
      have : a = v - b := by rw [← hv_sum, hc0, add_zero]; abel
      rw [this, map_sub]
    calc
      (δ / M) * ‖a‖ ≤ ‖OMA.S_mo_299381.flowDeriv Φ t x a‖ := ha_low
      _ = ‖OMA.S_mo_299381.flowDeriv Φ t x v - OMA.S_mo_299381.flowDeriv Φ t x b‖ := by rw [haeq]
      _ ≤ ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ + ‖OMA.S_mo_299381.flowDeriv Φ t x b‖ :=
        norm_sub_le _ _
      _ ≤ K' * Real.exp (-lam * t) + C * Real.exp (-lam * t) * ‖b‖ :=
        add_le_add (hdec t ht) (hEs_bound x hx t ht b hb)
      _ = A * Real.exp (-lam * t) := by dsimp [A]; ring
  have : v = b := by rw [← hv_sum, ha0, hc0, zero_add, add_zero]
  rw [this]
  exact hb

private lemma mem_Eu_of_decay {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x) (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    {Λ : Set E} (hΛ_inv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    {Es Eu : E → Submodule ℝ E}
    (h_span : ∀ x ∈ Λ, (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤)
    (h_d0 : ∀ x ∈ Λ, Disjoint (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x))
    (h_d12 : ∀ x ∈ Λ, Disjoint (Es x) (Eu x))
    (hEs_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Es x,
      OMA.S_mo_299381.flowDeriv Φ t x v ∈ Es (Φ (t, x)))
    {C lam δ M : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hδ : 0 < δ)
    (hX_bounds : ∀ x ∈ Λ, δ ≤ ‖OMA.S_mo_299381.flowVec Φ x‖ ∧
      ‖OMA.S_mo_299381.flowVec Φ x‖ ≤ M)
    (hEs_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (hEu_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    {x : E} (hx : x ∈ Λ) {v : E} {K' : ℝ} (hK'_nn : 0 ≤ K')
    (hdec : ∀ t : ℝ, 0 ≤ t →
      ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ ≤ K' * Real.exp (-lam * t)) :
    v ∈ Eu x := by
  let hs := split_isCompl_pairs (h_span x hx) (h_d0 x hx) (h_d12 x hx)
  let a := clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x) hs.1 v
  let b := clmProj (Es x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Eu x) hs.2.1 v
  let c := clmProj (Eu x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) hs.2.2 v
  have ha : a ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} := clmProj_mem _ _ _ v
  have hb : b ∈ Es x := clmProj_mem _ _ _ v
  have hc : c ∈ Eu x := clmProj_mem _ _ _ v
  have hv_sum : a + b + c = v := clmProj_sum_eq (h_span x hx) (h_d0 x hx) (h_d12 x hx) v
  have hM : 0 < M := lt_of_lt_of_le hδ (le_trans (hX_bounds x hx).1 (hX_bounds x hx).2)
  have hb0 : b = 0 := by
    by_contra hne
    have hpos : 0 < ‖b‖ := norm_pos_iff.mpr hne
    let A : ℝ := C * (K' + (M / δ) * ‖a‖ + C * ‖c‖)
    have hA_nn : 0 ≤ A :=
      mul_nonneg hC.le (add_nonneg (add_nonneg hK'_nn
        (mul_nonneg (div_nonneg hM.le hδ.le) (norm_nonneg a))) (mul_nonneg hC.le (norm_nonneg c)))
    refine exp_decay_contradiction hlam hA_nn hpos fun t ht => ?_
    have hinv : OMA.S_mo_299381.flowDeriv Φ t (Φ (-t, x))
        (OMA.S_mo_299381.flowDeriv Φ (-t) x b) = b := by
      simpa only [neg_neg] using flowDeriv_inv hΦ_cd hΦ_zero hΦ_add (-t) x b
    have h_es_t : OMA.S_mo_299381.flowDeriv Φ (-t) x b ∈ Es (Φ (-t, x)) :=
      hEs_inv (-t) x hx b hb
    have hb_le := hEs_bound (Φ (-t, x)) (hΛ_inv (-t) x hx) t ht _ h_es_t
    rw [hinv] at hb_le
    have hbeq : OMA.S_mo_299381.flowDeriv Φ (-t) x b =
        OMA.S_mo_299381.flowDeriv Φ (-t) x v - OMA.S_mo_299381.flowDeriv Φ (-t) x a -
          OMA.S_mo_299381.flowDeriv Φ (-t) x c := by
      have : b = v - a - c := by rw [← hv_sum]; abel
      rw [this, map_sub, map_sub]
    have hexp1 : Real.exp (-lam * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)
    have h_norm_b : ‖OMA.S_mo_299381.flowDeriv Φ (-t) x b‖ ≤ K' + (M / δ) * ‖a‖ + C * ‖c‖ := by
      rw [hbeq]
      have h1 : ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ ≤ K' := by
        calc ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ ≤ K' * Real.exp (-lam * t) := hdec t ht
        _ ≤ K' * 1 := mul_le_mul_of_nonneg_left hexp1 hK'_nn
        _ = K' := mul_one _
      have h2 := (span_flowVec_norm_bounds hΦ_cd hΦ_zero hΦ_add hΛ_inv hδ hX_bounds hx (-t) ha).1
      have h3 : ‖OMA.S_mo_299381.flowDeriv Φ (-t) x c‖ ≤ C * ‖c‖ := by
        calc ‖OMA.S_mo_299381.flowDeriv Φ (-t) x c‖ ≤ C * Real.exp (-lam * t) * ‖c‖ :=
          hEu_bound x hx t ht c hc
        _ ≤ C * 1 * ‖c‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 hC.le) (norm_nonneg c)
        _ = C * ‖c‖ := by ring
      calc
        ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v - OMA.S_mo_299381.flowDeriv Φ (-t) x a -
            OMA.S_mo_299381.flowDeriv Φ (-t) x c‖
            ≤ ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v - OMA.S_mo_299381.flowDeriv Φ (-t) x a‖ +
              ‖OMA.S_mo_299381.flowDeriv Φ (-t) x c‖ := norm_sub_le _ _
        _ ≤ (‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ + ‖OMA.S_mo_299381.flowDeriv Φ (-t) x a‖) +
            ‖OMA.S_mo_299381.flowDeriv Φ (-t) x c‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ K' + (M / δ) * ‖a‖ + C * ‖c‖ := by linarith
    calc
      ‖b‖ ≤ C * Real.exp (-lam * t) * ‖OMA.S_mo_299381.flowDeriv Φ (-t) x b‖ := hb_le
      _ ≤ C * Real.exp (-lam * t) * (K' + (M / δ) * ‖a‖ + C * ‖c‖) :=
        mul_le_mul_of_nonneg_left h_norm_b (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = A * Real.exp (-lam * t) := by dsimp [A]; ring
  have ha0 : a = 0 := by
    by_contra hne
    have hpos : 0 < (δ / M) * ‖a‖ := mul_pos (div_pos hδ hM) (norm_pos_iff.mpr hne)
    let A : ℝ := K' + C * ‖c‖
    have hA_nn : 0 ≤ A := add_nonneg hK'_nn (mul_nonneg hC.le (norm_nonneg c))
    refine exp_decay_contradiction hlam hA_nn hpos fun t ht => ?_
    have ha_low := (span_flowVec_norm_bounds hΦ_cd hΦ_zero hΦ_add hΛ_inv hδ hX_bounds hx (-t) ha).2
    have haeq : OMA.S_mo_299381.flowDeriv Φ (-t) x a =
        OMA.S_mo_299381.flowDeriv Φ (-t) x v - OMA.S_mo_299381.flowDeriv Φ (-t) x c := by
      have : a = v - c := by rw [← hv_sum, hb0, add_zero]; abel
      rw [this, map_sub]
    calc
      (δ / M) * ‖a‖ ≤ ‖OMA.S_mo_299381.flowDeriv Φ (-t) x a‖ := ha_low
      _ = ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v - OMA.S_mo_299381.flowDeriv Φ (-t) x c‖ := by
        rw [haeq]
      _ ≤ ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ + ‖OMA.S_mo_299381.flowDeriv Φ (-t) x c‖ :=
        norm_sub_le _ _
      _ ≤ K' * Real.exp (-lam * t) + C * Real.exp (-lam * t) * ‖c‖ :=
        add_le_add (hdec t ht) (hEu_bound x hx t ht c hc)
      _ = A * Real.exp (-lam * t) := by dsimp [A]; ring
  have : v = c := by rw [← hv_sum, ha0, hb0, zero_add, zero_add]
  rw [this]
  exact hc

private lemma uniform_proj_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x) (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    {Λ : Set E} (hΛ_cpct : IsCompact Λ) (hΛ_inv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    {Es Eu : E → Submodule ℝ E}
    (h_span : ∀ x ∈ Λ, (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤)
    (h_d0 : ∀ x ∈ Λ, Disjoint (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x))
    (h_d12 : ∀ x ∈ Λ, Disjoint (Es x) (Eu x))
    (hEs_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Es x,
      OMA.S_mo_299381.flowDeriv Φ t x v ∈ Es (Φ (t, x)))
    (hEu_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Eu x,
      OMA.S_mo_299381.flowDeriv Φ t x v ∈ Eu (Φ (t, x)))
    {C lam δ M : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hδ : 0 < δ)
    (hX_bounds : ∀ x ∈ Λ, δ ≤ ‖OMA.S_mo_299381.flowVec Φ x‖ ∧
      ‖OMA.S_mo_299381.flowVec Φ x‖ ≤ M)
    (hEs_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (hEu_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x (hx : x ∈ Λ) (v : E),
      let hs := split_isCompl_pairs (h_span x hx) (h_d0 x hx) (h_d12 x hx)
      ‖clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x) hs.1 v‖ ≤ B * ‖v‖ ∧
      ‖clmProj (Es x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Eu x) hs.2.1 v‖ ≤ B * ‖v‖ ∧
      ‖clmProj (Eu x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) hs.2.2 v‖ ≤ B * ‖v‖ := by
  classical
  by_contra h_unbd
  have hstep : ∀ n : ℕ, ∃ x : E, ∃ hx : x ∈ Λ, ∃ v : E,
      let hs := split_isCompl_pairs (h_span x hx) (h_d0 x hx) (h_d12 x hx)
      ((n : ℝ) + 1) * ‖v‖ <
        max ‖clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x) hs.1 v‖
          (max ‖clmProj (Es x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Eu x) hs.2.1 v‖
            ‖clmProj (Eu x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) hs.2.2 v‖) := by
    intro n
    by_contra hno
    apply h_unbd
    refine ⟨((n : ℝ) + 1), by positivity, fun x hx v => ?_⟩
    by_contra hbad
    apply hno
    refine ⟨x, hx, v, ?_⟩
    by_contra hle
    have hle' : max ‖clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x)
          (split_isCompl_pairs (h_span x hx) (h_d0 x hx) (h_d12 x hx)).1 v‖
        (max ‖clmProj (Es x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Eu x)
          (split_isCompl_pairs (h_span x hx) (h_d0 x hx) (h_d12 x hx)).2.1 v‖
        ‖clmProj (Eu x) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x)
          (split_isCompl_pairs (h_span x hx) (h_d0 x hx) (h_d12 x hx)).2.2 v‖) ≤
        ((n : ℝ) + 1) * ‖v‖ := le_of_not_gt hle
    exact hbad ⟨le_trans (le_max_left _ _) hle',
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle',
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle'⟩
  choose x hx v hv using hstep
  let R : ℕ → ℝ := fun n =>
    let hs := split_isCompl_pairs (h_span (x n) (hx n)) (h_d0 (x n) (hx n)) (h_d12 (x n) (hx n))
    max ‖clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x n)}) (Es (x n) ⊔ Eu (x n)) hs.1 (v n)‖
      (max ‖clmProj (Es (x n)) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x n)} ⊔ Eu (x n)) hs.2.1 (v n)‖
        ‖clmProj (Eu (x n)) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x n)} ⊔ Es (x n)) hs.2.2 (v n)‖)
  have hR_pos : ∀ n, 0 < R n := fun n =>
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg (v n))) (hv n)
  let a : ℕ → E := fun n =>
    let hs := split_isCompl_pairs (h_span (x n) (hx n)) (h_d0 (x n) (hx n)) (h_d12 (x n) (hx n))
    (R n)⁻¹ • clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x n)}) (Es (x n) ⊔ Eu (x n)) hs.1 (v n)
  let b : ℕ → E := fun n =>
    let hs := split_isCompl_pairs (h_span (x n) (hx n)) (h_d0 (x n) (hx n)) (h_d12 (x n) (hx n))
    (R n)⁻¹ • clmProj (Es (x n)) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x n)} ⊔ Eu (x n)) hs.2.1 (v n)
  let c : ℕ → E := fun n =>
    let hs := split_isCompl_pairs (h_span (x n) (hx n)) (h_d0 (x n) (hx n)) (h_d12 (x n) (hx n))
    (R n)⁻¹ • clmProj (Eu (x n)) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x n)} ⊔ Es (x n)) hs.2.2 (v n)
  have ha_mem : ∀ n, a n ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x n)} := fun n =>
    Submodule.smul_mem _ _ (clmProj_mem _ _ _ _)
  have hb_mem : ∀ n, b n ∈ Es (x n) := fun n => Submodule.smul_mem _ _ (clmProj_mem _ _ _ _)
  have hc_mem : ∀ n, c n ∈ Eu (x n) := fun n => Submodule.smul_mem _ _ (clmProj_mem _ _ _ _)
  choose α hα_eq using fun n => Submodule.mem_span_singleton.mp (ha_mem n)
  have ha_norm : ∀ n, ‖a n‖ ≤ 1 := fun n => by
    dsimp [a]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le), inv_mul_eq_div,
      div_le_one (hR_pos n)]
    exact le_max_left _ _
  have hb_norm : ∀ n, ‖b n‖ ≤ 1 := fun n => by
    dsimp [b]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le), inv_mul_eq_div,
      div_le_one (hR_pos n)]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hc_norm : ∀ n, ‖c n‖ ≤ 1 := fun n => by
    dsimp [c]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le), inv_mul_eq_div,
      div_le_one (hR_pos n)]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hmax1 : ∀ n, max ‖a n‖ (max ‖b n‖ ‖c n‖) = 1 := fun n => by
    dsimp [a, b, c]
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le)]
    rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr (hR_pos n).le),
      ← mul_max_of_nonneg _ _ (inv_nonneg.mpr (hR_pos n).le)]
    exact inv_mul_cancel₀ (hR_pos n).ne'
  have hα_bound : ∀ n, α n ∈ Set.Icc (-(1 / δ)) (1 / δ) := fun n => by
    have h1 : |α n| * δ ≤ 1 := by
      calc
        |α n| * δ ≤ |α n| * ‖OMA.S_mo_299381.flowVec Φ (x n)‖ :=
          mul_le_mul_of_nonneg_left (hX_bounds (x n) (hx n)).1 (abs_nonneg _)
        _ = ‖a n‖ := by rw [← hα_eq n, norm_smul, Real.norm_eq_abs]
        _ ≤ 1 := ha_norm n
    exact abs_le.mp ((le_div_iff₀ hδ).mpr h1)
  let S : Set (E × ℝ × E × E × E) :=
    Λ ×ˢ Set.Icc (-(1 / δ)) (1 / δ) ×ˢ closedBall (0 : E) 1 ×ˢ
      closedBall (0 : E) 1 ×ˢ closedBall (0 : E) 1
  have hS_cpct : IsCompact S :=
    hΛ_cpct.prod (isCompact_Icc.prod ((isCompact_closedBall (0 : E) 1).prod
      ((isCompact_closedBall (0 : E) 1).prod (isCompact_closedBall (0 : E) 1))))
  let seq : ℕ → E × ℝ × E × E × E := fun n => (x n, α n, a n, b n, c n)
  have hseq_mem : ∀ n, seq n ∈ S := fun n =>
    ⟨hx n, hα_bound n, mem_closedBall_zero_iff.mpr (ha_norm n),
      mem_closedBall_zero_iff.mpr (hb_norm n), mem_closedBall_zero_iff.mpr (hc_norm n)⟩
  rcases hS_cpct.tendsto_subseq hseq_mem with ⟨⟨x₀, α₀, a₀, b₀, c₀⟩, hmem₀, φ, hφ_mono, hφ_lim⟩
  have hx₀ : x₀ ∈ Λ := hmem₀.1
  have hlim_x : Tendsto (fun k => x (φ k)) atTop (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp hφ_lim
  have hlim_t1 : Tendsto (fun k => (α (φ k), a (φ k), b (φ k), c (φ k))) atTop
      (𝓝 (α₀, a₀, b₀, c₀)) :=
    continuous_snd.continuousAt.tendsto.comp hφ_lim
  have hlim_α : Tendsto (fun k => α (φ k)) atTop (𝓝 α₀) :=
    continuous_fst.continuousAt.tendsto.comp hlim_t1
  have hlim_t2 : Tendsto (fun k => (a (φ k), b (φ k), c (φ k))) atTop (𝓝 (a₀, b₀, c₀)) :=
    continuous_snd.continuousAt.tendsto.comp hlim_t1
  have hlim_a : Tendsto (fun k => a (φ k)) atTop (𝓝 a₀) :=
    continuous_fst.continuousAt.tendsto.comp hlim_t2
  have hlim_t3 : Tendsto (fun k => (b (φ k), c (φ k))) atTop (𝓝 (b₀, c₀)) :=
    continuous_snd.continuousAt.tendsto.comp hlim_t2
  have hlim_b : Tendsto (fun k => b (φ k)) atTop (𝓝 b₀) :=
    continuous_fst.continuousAt.tendsto.comp hlim_t3
  have hlim_c : Tendsto (fun k => c (φ k)) atTop (𝓝 c₀) :=
    continuous_snd.continuousAt.tendsto.comp hlim_t3
  have hsum_zero : a₀ + b₀ + c₀ = 0 := by
    have h1 : Tendsto (fun k => a (φ k) + b (φ k) + c (φ k)) atTop (𝓝 (a₀ + b₀ + c₀)) :=
      (hlim_a.add hlim_b).add hlim_c
    have hnorm0 : Tendsto (fun k => ‖a (φ k) + b (φ k) + c (φ k)‖) atTop (𝓝 0) := by
      have hbd : ∀ k, ‖a (φ k) + b (φ k) + c (φ k)‖ ≤ ((φ k : ℝ) + 1)⁻¹ := fun k => by
        let n := φ k
        have heq : a n + b n + c n = (R n)⁻¹ • v n := by
          dsimp [a, b, c]
          rw [← smul_add, ← smul_add,
            clmProj_sum_eq (h_span (x n) (hx n)) (h_d0 (x n) (hx n)) (h_d12 (x n) (hx n)) (v n)]
        rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hR_pos n).le)]
        have hlt : ((n : ℝ) + 1) * ‖v n‖ < R n := hv n
        have : ‖v n‖ ≤ R n / ((n : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          linarith
        calc (R n)⁻¹ * ‖v n‖ ≤ (R n)⁻¹ * (R n / ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr (hR_pos n).le)
        _ = ((n : ℝ) + 1)⁻¹ := by field_simp [(hR_pos n).ne']
      have h_nat : Tendsto (fun k => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_nat
        (fun k => norm_nonneg _) hbd
    exact norm_eq_zero.mp (tendsto_nhds_unique h1.norm hnorm0)
  have ha₀_mem : a₀ ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x₀} := by
    have hsmul : Tendsto (fun k => α (φ k) • OMA.S_mo_299381.flowVec Φ (x (φ k))) atTop
        (𝓝 (α₀ • OMA.S_mo_299381.flowVec Φ x₀)) :=
      hlim_α.smul ((continuous_flowVec hΦ_cd).continuousAt.tendsto.comp hlim_x)
    have heq : (fun k => α (φ k) • OMA.S_mo_299381.flowVec Φ (x (φ k))) = fun k => a (φ k) := by
      ext k; exact hα_eq (φ k)
    rw [heq] at hsmul
    rw [tendsto_nhds_unique hlim_a hsmul]
    exact Submodule.smul_mem _ α₀ (Submodule.subset_span (Set.mem_singleton _))
  have hb₀_mem : b₀ ∈ Es x₀ := by
    refine mem_Es_of_decay hΦ_cd hΦ_zero hΦ_add hΛ_inv h_span h_d0 h_d12 hEu_inv hC hlam hδ
      hX_bounds hEs_bound hEu_bound hx₀ hC.le fun t ht => ?_
    have hflim : Tendsto (fun k => ‖OMA.S_mo_299381.flowDeriv Φ t (x (φ k)) (b (φ k))‖) atTop
        (𝓝 ‖OMA.S_mo_299381.flowDeriv Φ t x₀ b₀‖) := by
      have hc : Continuous (fun p : E × E => OMA.S_mo_299381.flowDeriv Φ t p.1) :=
        (continuous_flowDeriv hΦ_cd).comp (continuous_const.prodMk continuous_fst)
      have hfd := ((hc.clm_apply continuous_snd).continuousAt (x := (x₀, b₀))).tendsto
      exact (hfd.comp (hlim_x.prodMk_nhds hlim_b)).norm
    refine le_of_tendsto hflim (Eventually.of_forall fun k => ?_)
    calc ‖OMA.S_mo_299381.flowDeriv Φ t (x (φ k)) (b (φ k))‖
        ≤ C * Real.exp (-lam * t) * ‖b (φ k)‖ := hEs_bound (x (φ k)) (hx (φ k)) t ht _ (hb_mem _)
      _ ≤ C * Real.exp (-lam * t) * 1 :=
        mul_le_mul_of_nonneg_left (hb_norm _) (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = C * Real.exp (-lam * t) := mul_one _
  have hc₀_mem : c₀ ∈ Eu x₀ := by
    refine mem_Eu_of_decay hΦ_cd hΦ_zero hΦ_add hΛ_inv h_span h_d0 h_d12 hEs_inv hC hlam hδ
      hX_bounds hEs_bound hEu_bound hx₀ hC.le fun t ht => ?_
    have hflim : Tendsto (fun k => ‖OMA.S_mo_299381.flowDeriv Φ (-t) (x (φ k)) (c (φ k))‖) atTop
        (𝓝 ‖OMA.S_mo_299381.flowDeriv Φ (-t) x₀ c₀‖) := by
      have hc : Continuous (fun p : E × E => OMA.S_mo_299381.flowDeriv Φ (-t) p.1) :=
        (continuous_flowDeriv hΦ_cd).comp (continuous_const.prodMk continuous_fst)
      have hfd := ((hc.clm_apply continuous_snd).continuousAt (x := (x₀, c₀))).tendsto
      exact (hfd.comp (hlim_x.prodMk_nhds hlim_c)).norm
    refine le_of_tendsto hflim (Eventually.of_forall fun k => ?_)
    calc ‖OMA.S_mo_299381.flowDeriv Φ (-t) (x (φ k)) (c (φ k))‖
        ≤ C * Real.exp (-lam * t) * ‖c (φ k)‖ := hEu_bound (x (φ k)) (hx (φ k)) t ht _ (hc_mem _)
      _ ≤ C * Real.exp (-lam * t) * 1 :=
        mul_le_mul_of_nonneg_left (hc_norm _) (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = C * Real.exp (-lam * t) := mul_one _
  have huniq := split_unique (h_d0 x₀ hx₀) (h_d12 x₀ hx₀) ha₀_mem (Submodule.zero_mem _)
    hb₀_mem (Submodule.zero_mem _) hc₀_mem (Submodule.zero_mem _) (by simpa using hsum_zero)
  have hlim_max : Tendsto (fun k => max ‖a (φ k)‖ (max ‖b (φ k)‖ ‖c (φ k)‖)) atTop
      (𝓝 (max ‖a₀‖ (max ‖b₀‖ ‖c₀‖))) :=
    hlim_a.norm.max (hlim_b.norm.max hlim_c.norm)
  have hconst1 : (fun k => max ‖a (φ k)‖ (max ‖b (φ k)‖ ‖c (φ k)‖)) = fun _ => (1 : ℝ) := by
    ext k; exact hmax1 (φ k)
  rw [hconst1] at hlim_max
  have hmax_eq1 : max ‖a₀‖ (max ‖b₀‖ ‖c₀‖) = 1 :=
    tendsto_nhds_unique hlim_max tendsto_const_nhds
  rw [huniq.1, huniq.2.1, huniq.2.2, norm_zero, max_self, max_self] at hmax_eq1
  norm_num at hmax_eq1

private lemma proj_pointwise_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Φ : ℝ × E → E} (hΦ_cd : ContDiff ℝ 1 Φ)
    (hΦ_zero : ∀ x, Φ (0, x) = x) (hΦ_add : ∀ s t x, Φ (s + t, x) = Φ (s, Φ (t, x)))
    {Λ : Set E} (hΛ_inv : ∀ t : ℝ, ∀ x ∈ Λ, Φ (t, x) ∈ Λ)
    {Es Eu : E → Submodule ℝ E}
    (h_span : ∀ x ∈ Λ, (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x} ⊔ Es x) ⊔ Eu x = ⊤)
    (h_d0 : ∀ x ∈ Λ, Disjoint (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x}) (Es x ⊔ Eu x))
    (h_d12 : ∀ x ∈ Λ, Disjoint (Es x) (Eu x))
    (hEs_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Es x,
      OMA.S_mo_299381.flowDeriv Φ t x v ∈ Es (Φ (t, x)))
    (hEu_inv : ∀ (t : ℝ), ∀ x ∈ Λ, ∀ v ∈ Eu x,
      OMA.S_mo_299381.flowDeriv Φ t x v ∈ Eu (Φ (t, x)))
    {C lam δ M B : ℝ} (hC : 0 < C) (hlam : 0 < lam) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hX_bounds : ∀ x ∈ Λ, δ ≤ ‖OMA.S_mo_299381.flowVec Φ x‖ ∧
      ‖OMA.S_mo_299381.flowVec Φ x‖ ≤ M)
    (hEs_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Es x,
      ‖OMA.S_mo_299381.flowDeriv Φ t x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (hEu_bound : ∀ x ∈ Λ, ∀ t : ℝ, 0 ≤ t → ∀ v ∈ Eu x,
      ‖OMA.S_mo_299381.flowDeriv Φ (-t) x v‖ ≤ C * Real.exp (-lam * t) * ‖v‖)
    (π0 πs πu : Λ → E →L[ℝ] E)
    (hπ0_mem : ∀ x : Λ, ∀ v, π0 x v ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x.1})
    (hπs_mem : ∀ x : Λ, ∀ v, πs x v ∈ Es x.1)
    (hπu_mem : ∀ x : Λ, ∀ v, πu x v ∈ Eu x.1)
    (hπ_sum : ∀ x : Λ, ∀ v, π0 x v + πs x v + πu x v = v)
    (hπ_bound : ∀ x : Λ, ∀ v,
      ‖π0 x v‖ ≤ B * ‖v‖ ∧ ‖πs x v‖ ≤ B * ‖v‖ ∧ ‖πu x v‖ ≤ B * ‖v‖)
    (v : E) :
    Continuous (fun x : Λ => (π0 x v, πs x v, πu x v)) := by
  classical
  rw [continuous_iff_seqContinuous]
  intro y x₀ hy
  by_contra hnot
  have hex : ∃ ε > 0, ∀ N : ℕ, ∃ n ≥ N,
      ε ≤ dist (π0 (y n) v, πs (y n) v, πu (y n) v) (π0 x₀ v, πs x₀ v, πu x₀ v) := by
    by_contra hall
    apply hnot
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_contra hne
    apply hall
    refine ⟨ε, hε, fun N => ?_⟩
    by_contra hnone
    apply hne
    refine ⟨N, fun n hn => ?_⟩
    exact lt_of_not_ge fun hge => hnone ⟨n, hn, hge⟩
  rcases hex with ⟨ε, hε, hfreq⟩
  let next : ℕ → ℕ := Nat.rec
    (Classical.choose (hfreq 0))
    (fun _ prev => Classical.choose (hfreq (prev + 1)))
  have hnext_spec : ∀ k, ε ≤ dist (π0 (y (next k)) v, πs (y (next k)) v, πu (y (next k)) v)
      (π0 x₀ v, πs x₀ v, πu x₀ v) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hfreq 0)).2
    | succ k => exact (Classical.choose_spec (hfreq (next k + 1))).2
  have hnext_mono : StrictMono next := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hge : next k + 1 ≤ next (k + 1) := (Classical.choose_spec (hfreq (next k + 1))).1
    exact Nat.lt_of_succ_le hge
  let x' : ℕ → E := fun k => (y (next k)).1
  have hx' : ∀ k, x' k ∈ Λ := fun k => (y (next k)).2
  let a : ℕ → E := fun k => π0 (y (next k)) v
  let b : ℕ → E := fun k => πs (y (next k)) v
  let c : ℕ → E := fun k => πu (y (next k)) v
  have ha_mem : ∀ k, a k ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ (x' k)} := fun k =>
    hπ0_mem _ v
  choose α hα_eq using fun k => Submodule.mem_span_singleton.mp (ha_mem k)
  let Rα : ℝ := B * ‖v‖ / δ
  let Rv : ℝ := B * ‖v‖
  have hα_bd : ∀ k, α k ∈ Set.Icc (-Rα) Rα := fun k => by
    have h1 : |α k| * δ ≤ Rv := by
      calc |α k| * δ ≤ |α k| * ‖OMA.S_mo_299381.flowVec Φ (x' k)‖ :=
            mul_le_mul_of_nonneg_left (hX_bounds (x' k) (hx' k)).1 (abs_nonneg _)
        _ = ‖a k‖ := by rw [← hα_eq k, norm_smul, Real.norm_eq_abs]
        _ ≤ B * ‖v‖ := (hπ_bound (y (next k)) v).1
    exact abs_le.mp ((le_div_iff₀ hδ).mpr h1)
  let S : Set (ℝ × E × E × E) :=
    Set.Icc (-Rα) Rα ×ˢ closedBall (0 : E) Rv ×ˢ closedBall (0 : E) Rv ×ˢ closedBall (0 : E) Rv
  have hS_cpct : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall (0 : E) Rv).prod
      ((isCompact_closedBall (0 : E) Rv).prod (isCompact_closedBall (0 : E) Rv)))
  let seq : ℕ → ℝ × E × E × E := fun k => (α k, a k, b k, c k)
  have hseq_mem : ∀ k, seq k ∈ S := fun k =>
    ⟨hα_bd k, mem_closedBall_zero_iff.mpr (hπ_bound _ v).1,
      mem_closedBall_zero_iff.mpr (hπ_bound _ v).2.1,
      mem_closedBall_zero_iff.mpr (hπ_bound _ v).2.2⟩
  rcases hS_cpct.tendsto_subseq hseq_mem with ⟨⟨α₀, a₀, b₀, c₀⟩, _, ψ, hψ_mono, hψ_lim⟩
  have hlim_y : Tendsto (fun j => (y (next (ψ j))).1) atTop (𝓝 x₀.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp
      (hy.comp ((hnext_mono.comp hψ_mono).tendsto_atTop))
  have hlim_α : Tendsto (fun j => α (ψ j)) atTop (𝓝 α₀) :=
    continuous_fst.continuousAt.tendsto.comp hψ_lim
  have hlim_t1 : Tendsto (fun j => (a (ψ j), b (ψ j), c (ψ j))) atTop (𝓝 (a₀, b₀, c₀)) :=
    continuous_snd.continuousAt.tendsto.comp hψ_lim
  have hlim_a : Tendsto (fun j => a (ψ j)) atTop (𝓝 a₀) :=
    continuous_fst.continuousAt.tendsto.comp hlim_t1
  have hlim_t2 : Tendsto (fun j => (b (ψ j), c (ψ j))) atTop (𝓝 (b₀, c₀)) :=
    continuous_snd.continuousAt.tendsto.comp hlim_t1
  have hlim_b : Tendsto (fun j => b (ψ j)) atTop (𝓝 b₀) :=
    continuous_fst.continuousAt.tendsto.comp hlim_t2
  have hlim_c : Tendsto (fun j => c (ψ j)) atTop (𝓝 c₀) :=
    continuous_snd.continuousAt.tendsto.comp hlim_t2
  have hsum_eq : a₀ + b₀ + c₀ = v := by
    have hconst : (fun j => a (ψ j) + b (ψ j) + c (ψ j)) = fun _ => v := by
      ext j; exact hπ_sum (y (next (ψ j))) v
    have hlim_sum := (hlim_a.add hlim_b).add hlim_c
    rw [hconst] at hlim_sum
    exact tendsto_nhds_unique hlim_sum tendsto_const_nhds
  have ha₀_mem : a₀ ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x₀.1} := by
    have hsmul : Tendsto (fun j => α (ψ j) • OMA.S_mo_299381.flowVec Φ (x' (ψ j))) atTop
        (𝓝 (α₀ • OMA.S_mo_299381.flowVec Φ x₀.1)) :=
      hlim_α.smul ((continuous_flowVec hΦ_cd).continuousAt.tendsto.comp hlim_y)
    have heq : (fun j => α (ψ j) • OMA.S_mo_299381.flowVec Φ (x' (ψ j))) =
        fun j => a (ψ j) := by ext j; exact hα_eq (ψ j)
    rw [heq] at hsmul
    rw [tendsto_nhds_unique hlim_a hsmul]
    exact Submodule.smul_mem _ α₀ (Submodule.subset_span (Set.mem_singleton _))
  have hb₀_mem : b₀ ∈ Es x₀.1 := by
    refine mem_Es_of_decay hΦ_cd hΦ_zero hΦ_add hΛ_inv h_span h_d0 h_d12 hEu_inv hC hlam hδ
      hX_bounds hEs_bound hEu_bound x₀.2 (mul_nonneg hC.le (mul_nonneg hB (norm_nonneg v)))
      fun t ht => ?_
    have hflim : Tendsto (fun j => ‖OMA.S_mo_299381.flowDeriv Φ t (x' (ψ j)) (b (ψ j))‖) atTop
        (𝓝 ‖OMA.S_mo_299381.flowDeriv Φ t x₀.1 b₀‖) := by
      have hc : Continuous (fun p : E × E => OMA.S_mo_299381.flowDeriv Φ t p.1) :=
        (continuous_flowDeriv hΦ_cd).comp (continuous_const.prodMk continuous_fst)
      have hfd := ((hc.clm_apply continuous_snd).continuousAt (x := (x₀.1, b₀))).tendsto
      exact (hfd.comp (hlim_y.prodMk_nhds hlim_b)).norm
    refine le_of_tendsto hflim (Eventually.of_forall fun j => ?_)
    calc ‖OMA.S_mo_299381.flowDeriv Φ t (x' (ψ j)) (b (ψ j))‖
        ≤ C * Real.exp (-lam * t) * ‖b (ψ j)‖ :=
          hEs_bound (x' (ψ j)) (hx' (ψ j)) t ht _ (hπs_mem _ v)
      _ ≤ C * Real.exp (-lam * t) * (B * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hπ_bound _ v).2.1 (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = C * (B * ‖v‖) * Real.exp (-lam * t) := by ring
  have hc₀_mem : c₀ ∈ Eu x₀.1 := by
    refine mem_Eu_of_decay hΦ_cd hΦ_zero hΦ_add hΛ_inv h_span h_d0 h_d12 hEs_inv hC hlam hδ
      hX_bounds hEs_bound hEu_bound x₀.2 (mul_nonneg hC.le (mul_nonneg hB (norm_nonneg v)))
      fun t ht => ?_
    have hflim : Tendsto (fun j => ‖OMA.S_mo_299381.flowDeriv Φ (-t) (x' (ψ j)) (c (ψ j))‖) atTop
        (𝓝 ‖OMA.S_mo_299381.flowDeriv Φ (-t) x₀.1 c₀‖) := by
      have hc : Continuous (fun p : E × E => OMA.S_mo_299381.flowDeriv Φ (-t) p.1) :=
        (continuous_flowDeriv hΦ_cd).comp (continuous_const.prodMk continuous_fst)
      have hfd := ((hc.clm_apply continuous_snd).continuousAt (x := (x₀.1, c₀))).tendsto
      exact (hfd.comp (hlim_y.prodMk_nhds hlim_c)).norm
    refine le_of_tendsto hflim (Eventually.of_forall fun j => ?_)
    calc ‖OMA.S_mo_299381.flowDeriv Φ (-t) (x' (ψ j)) (c (ψ j))‖
        ≤ C * Real.exp (-lam * t) * ‖c (ψ j)‖ :=
          hEu_bound (x' (ψ j)) (hx' (ψ j)) t ht _ (hπu_mem _ v)
      _ ≤ C * Real.exp (-lam * t) * (B * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hπ_bound _ v).2.2 (mul_nonneg hC.le (Real.exp_pos _).le)
      _ = C * (B * ‖v‖) * Real.exp (-lam * t) := by ring
  have huniq := split_unique (h_d0 x₀.1 x₀.2) (h_d12 x₀.1 x₀.2) ha₀_mem (hπ0_mem x₀ v)
    hb₀_mem (hπs_mem x₀ v) hc₀_mem (hπu_mem x₀ v) (hsum_eq.trans (hπ_sum x₀ v).symm)
  have hlim_dist : Tendsto (fun j => dist (a (ψ j), b (ψ j), c (ψ j)) (π0 x₀ v, πs x₀ v, πu x₀ v))
      atTop (𝓝 (dist (a₀, b₀, c₀) (π0 x₀ v, πs x₀ v, πu x₀ v))) :=
    ((hlim_a.prodMk_nhds (hlim_b.prodMk_nhds hlim_c)).dist tendsto_const_nhds)
  have hge_eps : ε ≤ dist (a₀, b₀, c₀) (π0 x₀ v, πs x₀ v, πu x₀ v) :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim_dist fun j => hnext_spec (ψ j)
  rw [huniq.1, huniq.2.1, huniq.2.2, dist_self] at hge_eps
  linarith

private lemma clm_continuous_of_pointwise {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : X → E →L[ℝ] E) (hP : ∀ v : E, Continuous (fun x => P x v)) :
    Continuous P := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let b := Module.finBasis ℝ E
  let coordCLM : Fin (Module.finrank ℝ E) → (E →L[ℝ] ℝ) := fun i =>
    ⟨b.coord i, (b.coord i).continuous_of_finiteDimensional⟩
  have hbd : ∀ y : X, ‖P y - P x‖ ≤
      ∑ i : Fin (Module.finrank ℝ E), ‖coordCLM i‖ * ‖P y (b i) - P x (b i)‖ := by
    intro y
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ =>
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
    have hv_sum : v = ∑ i, b.coord i v • b i := (b.sum_repr v).symm
    have hsub : (P y - P x) v = ∑ i, b.coord i v • (P y (b i) - P x (b i)) := by
      conv_lhs => rw [hv_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, sub_apply]
    rw [hsub]
    calc ‖∑ i, b.coord i v • (P y (b i) - P x (b i))‖
        ≤ ∑ i, ‖b.coord i v • (P y (b i) - P x (b i))‖ := norm_sum_le _ _
      _ = ∑ i, |b.coord i v| * ‖P y (b i) - P x (b i)‖ := by
          refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i, (‖coordCLM i‖ * ‖v‖) * ‖P y (b i) - P x (b i)‖ := by
          refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact (coordCLM i).le_opNorm v
      _ = (∑ i, ‖coordCLM i‖ * ‖P y (b i) - P x (b i)‖) * ‖v‖ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
  have hsum_tend : Tendsto (fun y : X =>
      ∑ i : Fin (Module.finrank ℝ E), ‖coordCLM i‖ * ‖P y (b i) - P x (b i)‖) (𝓝 x) (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _i : Fin (Module.finrank ℝ E), ‖coordCLM _i‖ * (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hP (b i)).continuousAt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
    (fun y => norm_nonneg _) hbd

private lemma finrank_locallyConstant_of_proj {X E : Type} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : X → Submodule ℝ E) (P : X → E →L[ℝ] E) (hP_cont : Continuous P)
    (hP_mem : ∀ x v, P x v ∈ V x) (hP_id : ∀ x, ∀ v ∈ V x, P x v = v) :
    IsLocallyConstant (fun x => Module.finrank ℝ (V x)) := by
  intro s
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hU : P ⁻¹' ball (P x) 1 ∈ 𝓝 x :=
    (isOpen_ball.preimage hP_cont).mem_nhds (mem_ball_self zero_lt_one)
  refine Filter.mem_of_superset hU fun y hy => ?_
  have hnorm : ‖P y - P x‖ < 1 := mem_ball_iff_norm.mp hy
  have hnorm' : ‖P x - P y‖ < 1 := by rwa [norm_sub_rev]
  have inj_of : ∀ (a b : X), ‖P a - P b‖ < 1 →
      Function.Injective (fun v : V a => (⟨P b v.1, hP_mem b v.1⟩ : V b)) := by
    intro a b hab v1 v2 heq
    have hv_sub : v1.1 - v2.1 ∈ V a := Submodule.sub_mem _ v1.2 v2.2
    have hzero : P b (v1.1 - v2.1) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val heq
    have hle : ‖v1.1 - v2.1‖ ≤ ‖P a - P b‖ * ‖v1.1 - v2.1‖ := by
      calc ‖v1.1 - v2.1‖ = ‖P a (v1.1 - v2.1) - P b (v1.1 - v2.1)‖ := by
            rw [hP_id a _ hv_sub, hzero, sub_zero]
        _ = ‖(P a - P b) (v1.1 - v2.1)‖ := rfl
        _ ≤ ‖P a - P b‖ * ‖v1.1 - v2.1‖ := (P a - P b).le_opNorm _
    by_contra hne
    have hpos : 0 < ‖v1.1 - v2.1‖ := norm_sub_pos_iff.mpr fun h => hne (Subtype.ext h)
    have h1 : (1 : ℝ) ≤ ‖P a - P b‖ := by nlinarith
    exact not_lt_of_ge h1 hab
  let fxy : V x →ₗ[ℝ] V y :=
    { toFun := fun v => ⟨P y v.1, hP_mem y v.1⟩
      map_add' := fun u v => Subtype.ext (map_add (P y) u.1 v.1)
      map_smul' := fun r v => Subtype.ext (map_smul (P y) r v.1) }
  let fyx : V y →ₗ[ℝ] V x :=
    { toFun := fun v => ⟨P x v.1, hP_mem x v.1⟩
      map_add' := fun u v => Subtype.ext (map_add (P x) u.1 v.1)
      map_smul' := fun r v => Subtype.ext (map_smul (P x) r v.1) }
  have hle1 : Module.finrank ℝ (V x) ≤ Module.finrank ℝ (V y) :=
    LinearMap.finrank_le_finrank_of_injective (show Function.Injective fxy from inj_of x y hnorm')
  have hle2 : Module.finrank ℝ (V y) ≤ Module.finrank ℝ (V x) :=
    LinearMap.finrank_le_finrank_of_injective (show Function.Injective fyx from inj_of y x hnorm)
  have heq : Module.finrank ℝ (V y) = Module.finrank ℝ (V x) := le_antisymm hle2 hle1
  change Module.finrank ℝ (V y) ∈ s
  rw [heq]
  exact hx

end MO299381

open Metric Filter in
theorem OMA.solution : type_of% @OMA.S_mo_299381.main := by
  intro E _ _ _ Φ Λ Es Eu C lam hΦ_cd hΦ_zero hΦ_add hΛ_cpct hΛ_inv hX_ne
    h_span h_d0 h_d12 hEs_inv hEu_inv hC hlam hEs_bound hEu_bound
  by_cases hΛ : Λ.Nonempty
  · obtain ⟨x_min, hx_min, h_isMin⟩ :=
      hΛ_cpct.exists_isMinOn hΛ (MO299381.continuous_flowVec hΦ_cd).norm.continuousOn
    obtain ⟨x_max, hx_max, h_isMax⟩ :=
      hΛ_cpct.exists_isMaxOn hΛ (MO299381.continuous_flowVec hΦ_cd).norm.continuousOn
    let δ : ℝ := ‖OMA.S_mo_299381.flowVec Φ x_min‖
    let M : ℝ := ‖OMA.S_mo_299381.flowVec Φ x_max‖
    have hδ : 0 < δ := norm_pos_iff.mpr (hX_ne x_min hx_min)
    have hX_bounds : ∀ x ∈ Λ, δ ≤ ‖OMA.S_mo_299381.flowVec Φ x‖ ∧
        ‖OMA.S_mo_299381.flowVec Φ x‖ ≤ M := fun x hx =>
      ⟨h_isMin hx, h_isMax hx⟩
    obtain ⟨B, hB, h_unif⟩ := MO299381.uniform_proj_bound hΦ_cd hΦ_zero hΦ_add
      hΛ_cpct hΛ_inv h_span h_d0 h_d12 hEs_inv hEu_inv hC hlam hδ hX_bounds hEs_bound hEu_bound
    let π0 : Λ → E →L[ℝ] E := fun x =>
      let hs := MO299381.split_isCompl_pairs (h_span x.1 x.2) (h_d0 x.1 x.2) (h_d12 x.1 x.2)
      MO299381.clmProj (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x.1}) (Es x.1 ⊔ Eu x.1) hs.1
    let πs : Λ → E →L[ℝ] E := fun x =>
      let hs := MO299381.split_isCompl_pairs (h_span x.1 x.2) (h_d0 x.1 x.2) (h_d12 x.1 x.2)
      MO299381.clmProj (Es x.1) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x.1} ⊔ Eu x.1) hs.2.1
    let πu : Λ → E →L[ℝ] E := fun x =>
      let hs := MO299381.split_isCompl_pairs (h_span x.1 x.2) (h_d0 x.1 x.2) (h_d12 x.1 x.2)
      MO299381.clmProj (Eu x.1) (Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x.1} ⊔ Es x.1) hs.2.2
    have hπ0_mem : ∀ x : Λ, ∀ v, π0 x v ∈ Submodule.span ℝ {OMA.S_mo_299381.flowVec Φ x.1} :=
      fun x v => MO299381.clmProj_mem _ _ _ v
    have hπs_mem : ∀ x : Λ, ∀ v, πs x v ∈ Es x.1 :=
      fun x v => MO299381.clmProj_mem _ _ _ v
    have hπu_mem : ∀ x : Λ, ∀ v, πu x v ∈ Eu x.1 :=
      fun x v => MO299381.clmProj_mem _ _ _ v
    have hπ_sum : ∀ x : Λ, ∀ v, π0 x v + πs x v + πu x v = v :=
      fun x v => MO299381.clmProj_sum_eq (h_span x.1 x.2) (h_d0 x.1 x.2) (h_d12 x.1 x.2) v
    have h_ptwise : ∀ v : E, Continuous (fun x : Λ => (π0 x v, πs x v, πu x v)) := fun v =>
      MO299381.proj_pointwise_continuous hΦ_cd hΦ_zero hΦ_add hΛ_inv h_span h_d0 h_d12
        hEs_inv hEu_inv hC hlam hδ hB hX_bounds hEs_bound hEu_bound π0 πs πu
        hπ0_mem hπs_mem hπu_mem hπ_sum (fun x v => h_unif x.1 x.2 v) v
    have hπ0_cont : Continuous π0 :=
      MO299381.clm_continuous_of_pointwise π0 fun v => continuous_fst.comp (h_ptwise v)
    have hπs_cont : Continuous πs :=
      MO299381.clm_continuous_of_pointwise πs fun v =>
        continuous_fst.comp (continuous_snd.comp (h_ptwise v))
    have hπu_cont : Continuous πu :=
      MO299381.clm_continuous_of_pointwise πu fun v =>
        continuous_snd.comp (continuous_snd.comp (h_ptwise v))
    refine ⟨⟨π0, πs, πu, hπ0_cont, hπs_cont, hπu_cont, fun x v =>
        ⟨hπ0_mem x v, hπs_mem x v, hπu_mem x v, hπ_sum x v⟩⟩, ?_, ?_⟩
    · refine MO299381.finrank_locallyConstant_of_proj (fun x : Λ => Es x.1) πs hπs_cont
        hπs_mem fun x v hv => MO299381.clmProj_of_mem_left _ _ _ hv
    · refine MO299381.finrank_locallyConstant_of_proj (fun x : Λ => Eu x.1) πu hπu_cont
        hπu_mem fun x v hv => MO299381.clmProj_of_mem_left _ _ _ hv
  · have hEmpty : IsEmpty Λ := ⟨fun x => hΛ ⟨x.1, x.2⟩⟩
    refine ⟨⟨0, 0, 0, continuous_of_discreteTopology, continuous_of_discreteTopology,
        continuous_of_discreteTopology, fun x => False.elim (hEmpty.false x)⟩,
      fun s => isOpen_discrete _, fun s => isOpen_discrete _⟩
