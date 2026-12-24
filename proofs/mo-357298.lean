import OMAStatements.S_mo_357298

open OMA.S_mo_357298
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ContDiff

namespace OMA.P_mo_357298

noncomputable def qE (n : ℕ) : ℝ≥0 := (n : ℝ≥0) / 2

noncomputable def RE (n : ℕ) : ℝ≥0 := (n : ℝ≥0) / ((n : ℝ≥0) - 2)

lemma two_le (n : ℕ) (hn : 3 ≤ n) : (2 : ℝ≥0) ≤ (n : ℝ≥0) := by
  exact_mod_cast (by omega : 2 ≤ n)

lemma sob_coe (n : ℕ) (hn : 3 ≤ n) : ((sobExp n : ℝ≥0) : ℝ) = 2 + 4 / ((n : ℝ) - 2) := by
  unfold sobExp
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_sub (two_le n hn)]
  norm_num

lemma qE_coe (n : ℕ) : ((qE n : ℝ≥0) : ℝ) = (n : ℝ) / 2 := by
  unfold qE
  rw [NNReal.coe_div]
  norm_num

lemma RE_coe (n : ℕ) (hn : 3 ≤ n) : ((RE n : ℝ≥0) : ℝ) = (n : ℝ) / ((n : ℝ) - 2) := by
  unfold RE
  rw [NNReal.coe_div, NNReal.coe_sub (two_le n hn)]
  norm_num

lemma ne0 (x : ℝ≥0) (h : (0 : ℝ) < x) : x ≠ 0 := by
  rintro rfl
  simp at h

lemma holder_of (a b c : ℝ≥0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : (a : ℝ)⁻¹ + (b : ℝ)⁻¹ = (c : ℝ)⁻¹) :
    ENNReal.HolderTriple (a : ℝ≥0∞) (b : ℝ≥0∞) (c : ℝ≥0∞) := by
  constructor
  rw [← ENNReal.coe_inv ha, ← ENNReal.coe_inv hb, ← ENNReal.coe_inv hc, ← ENNReal.coe_add,
    ENNReal.coe_inj]
  apply NNReal.eq
  push_cast
  exact h

lemma exps (n : ℕ) (hn : 3 ≤ n) :
    ENNReal.HolderTriple (sobExp n : ℝ≥0∞) (sobExp n : ℝ≥0∞) (RE n : ℝ≥0∞) ∧
    ENNReal.HolderTriple (qE n : ℝ≥0∞) (RE n : ℝ≥0∞) 1 ∧
    Fact (1 ≤ (RE n : ℝ≥0∞)) ∧ Fact (1 ≤ (qE n : ℝ≥0∞)) := by
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hs : (0 : ℝ) < (sobExp n : ℝ) := by
    rw [sob_coe n hn]
    have := div_pos (by norm_num : (0 : ℝ) < 4) h2
    linarith
  have hr : (0 : ℝ) < (RE n : ℝ) := by
    rw [RE_coe n hn]
    exact div_pos (by linarith) h2
  have hq : (0 : ℝ) < (qE n : ℝ) := by
    rw [qE_coe n]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply holder_of _ _ _ (ne0 _ hs) (ne0 _ hs) (ne0 _ hr)
    rw [sob_coe n hn, RE_coe n hn]
    field_simp
    ring
  · have := holder_of (qE n) (RE n) 1 (ne0 _ hq) (ne0 _ hr) one_ne_zero (by
      rw [qE_coe n, RE_coe n hn]
      field_simp
      push_cast
      ring)
    simpa using this
  · refine ⟨ENNReal.one_le_coe_iff.mpr ?_⟩
    rw [← NNReal.coe_le_coe, RE_coe n hn, NNReal.coe_one, le_div_iff₀ h2]
    linarith
  · refine ⟨ENNReal.one_le_coe_iff.mpr ?_⟩
    rw [← NNReal.coe_le_coe, qE_coe n, NNReal.coe_one, le_div_iff₀ (by norm_num)]
    linarith

noncomputable def J (n : ℕ) (U : Rn n → ℝ)
    (ψ : Lp ℝ (sobExp n : ℝ≥0∞) (volume : Measure (Rn n))) : ℝ :=
  ∫ x, U x * (ψ x) ^ 2

lemma J_props (n : ℕ) (hn : 3 ≤ n) (U : Rn n → ℝ) (hU : MemLp U (qE n) volume) :
    Continuous (J n U) ∧
      ∀ ψ : Lp ℝ (sobExp n : ℝ≥0∞) (volume : Measure (Rn n)),
        Integrable (fun x => U x * (ψ x) ^ 2) := by
  obtain ⟨hT1, hT2, hF1, hF2⟩ := exps n hn
  refine ⟨?_, fun ψ => ?_⟩
  · let B := ContinuousLinearMap.mul ℝ ℝ
    let Ul := hU.toLp U
    have heq : J n U = fun ψ => B.lpPairing volume (qE n : ℝ≥0∞) (RE n : ℝ≥0∞) Ul
        (B.holderL volume (sobExp n : ℝ≥0∞) (sobExp n : ℝ≥0∞) (RE n : ℝ≥0∞) ψ ψ) := by
      funext ψ
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      unfold J
      apply integral_congr_ae
      filter_upwards [hU.coeFn_toLp, B.coeFn_holder (r := (RE n : ℝ≥0∞)) ψ ψ] with x h1 h2
      simp only [ContinuousLinearMap.holderL_apply_apply]
      rw [h1, h2]
      simp [B, pow_two]
    rw [heq]
    exact (B.lpPairing volume (qE n : ℝ≥0∞) (RE n : ℝ≥0∞) Ul).continuous.comp
      ((B.holderL volume (sobExp n : ℝ≥0∞) (sobExp n : ℝ≥0∞) (RE n : ℝ≥0∞)).continuous₂.comp
        (continuous_id.prodMk continuous_id))
  · have h1 : MemLp (fun x => ψ x * ψ x) (RE n : ℝ≥0∞) volume :=
      (Lp.memLp ψ).mul' (Lp.memLp ψ)
    have h2 : MemLp (fun x => U x * (ψ x * ψ x)) 1 volume := h1.mul' hU
    exact (memLp_one_iff_integrable.mp h2).congr (ae_of_all _ fun x => by simp [pow_two])

lemma sobolev (n : ℕ) (hn : 3 ≤ n) : ∃ S : ℝ, ∀ w ∈ homSobolev n, ‖w.1‖ ≤ S * ‖w.2‖ := by
  refine ⟨(eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Rn n)) ((2 : ℝ≥0) : ℝ) : ℝ), ?_⟩
  have hcl : IsClosed {w : Amb n | ‖w.1‖ ≤
      (eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Rn n)) ((2 : ℝ≥0) : ℝ) : ℝ) * ‖w.2‖} :=
    isClosed_le (continuous_norm.comp continuous_fst)
      (continuous_const.mul (continuous_norm.comp continuous_snd))
  intro w hw
  refine closure_minimal ?_ hcl hw
  rintro w ⟨φ, hφ, hs, h1, h2⟩
  have key := eLpNorm_le_eLpNorm_fderiv_of_eq_inner (volume : Measure (Rn n))
    (hφ.of_le (by simp)) hs (p := 2) (p' := sobExp n) (by norm_num) (by simp; omega) (by
      rw [sob_coe n hn]
      simp only [finrank_euclideanSpace_fin]
      have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (n : ℝ) - 2 ≠ 0 := by intro h; linarith
      have h0 : (n : ℝ) ≠ 0 := by intro h; linarith
      have he : (2 : ℝ) + 4 / ((n : ℝ) - 2) = 2 * n / (n - 2) := by
        field_simp
        ring
      push_cast
      rw [he, inv_div]
      field_simp)
  simp only [ENNReal.coe_ofNat] at key
  show ‖w.1‖ ≤ _ * ‖w.2‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h1, eLpNorm_congr_ae h2]
  have hfin : eLpNorm (fderiv ℝ φ) 2 volume ≠ ⊤ := by
    rw [← eLpNorm_congr_ae h2]
    exact Lp.eLpNorm_ne_top _
  calc (eLpNorm φ (sobExp n) volume).toReal
      ≤ ((eLpNormLESNormFDerivOfEqInnerConst (volume : Measure (Rn n)) ((2 : ℝ≥0) : ℝ) : ℝ≥0∞) *
          eLpNorm (fderiv ℝ φ) 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) key
    _ = _ := by rw [ENNReal.toReal_mul]; rfl

noncomputable def TG (n : ℕ) : Submodule ℝ (Amb n) where
  carrier := testGraphs n
  add_mem' := by
    rintro a b ⟨φ, hφ, hs, h1, h2⟩ ⟨χ, hχ, ht, k1, k2⟩
    refine ⟨fun y => φ y + χ y, hφ.add hχ, hs.add ht, ?_, ?_⟩
    · filter_upwards [Lp.coeFn_add a.1 b.1, h1, k1] with x hx h1x k1x
      simp only [Prod.fst_add] at hx ⊢
      rw [hx]
      simp [h1x, k1x]
    · have hd : fderiv ℝ (fun y => φ y + χ y) = fun x => fderiv ℝ φ x + fderiv ℝ χ x := by
        funext x
        exact fderiv_add ((hφ.differentiable (by simp)) x) ((hχ.differentiable (by simp)) x)
      rw [hd]
      filter_upwards [Lp.coeFn_add a.2 b.2, h2, k2] with x hx h2x k2x
      simp only [Prod.snd_add] at hx ⊢
      rw [hx]
      simp [h2x, k2x]
  zero_mem' := by
    refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_, ?_⟩
    · exact Lp.coeFn_zero _ _ _
    · have hz : fderiv ℝ (fun _ : Rn n => (0 : ℝ)) = 0 := by
        funext x
        simp
      rw [hz]
      exact Lp.coeFn_zero _ _ _
  smul_mem' := by
    rintro c a ⟨φ, hφ, hs, h1, h2⟩
    refine ⟨fun y => c • φ y, hφ.const_smul c, hs.mono (Function.support_const_smul_subset c φ),
      ?_, ?_⟩
    · filter_upwards [Lp.coeFn_smul c a.1, h1] with x hx h1x
      simp only [Prod.smul_fst] at hx ⊢
      rw [hx]
      simp [h1x]
    · have hd : fderiv ℝ (fun y => c • φ y) = fun x => c • fderiv ℝ φ x := by
        funext x
        exact fderiv_const_smul ((hφ.differentiable (by simp)) x) c
      rw [hd]
      filter_upwards [Lp.coeFn_smul c a.2, h2] with x hx h2x
      simp only [Prod.smul_snd] at hx ⊢
      rw [hx]
      simp [h2x]

set_option maxHeartbeats 2000000 in
lemma perturb (n : ℕ) (hn : 3 ≤ n) (V U : Rn n → ℝ) (hUV : ∀ x, -U x ≤ V x)
    (hU : MemLp U (qE n) volume) (ε : ℝ) (hε : 0 < ε)
    (W : Submodule ℝ (Amb n)) (hWf : FiniteDimensional ℝ W)
    (hWs : (W : Set (Amb n)) ⊆ homSobolev n)
    (hWq : ∀ w ∈ W, Integrable (fun x => V x * (w.1 x) ^ 2) ∧ qForm n V w ≤ 0) :
    (Module.finrank ℝ W : ℕ∞) ≤ countEig n (fun x => (-(1 + ε)) * U x) := by
  obtain ⟨hJc, hJi⟩ := J_props n hn U hU
  obtain ⟨S, hS⟩ := sobolev n hn
  let Q : Amb n → ℝ := fun w => ‖w.2‖ ^ 2 - (1 + ε) * J n U w.1
  have hQc : Continuous Q :=
    ((continuous_norm.comp continuous_snd).pow 2).sub
      (continuous_const.mul (hJc.comp continuous_fst))
  have hQform : ∀ w, qForm n (fun x => (-(1 + ε)) * U x) w = Q w := by
    intro w
    simp only [qForm, Q, J]
    rw [show (fun x => -(1 + ε) * U x * (w.1 x) ^ 2) =
      fun x => (-(1 + ε)) * (U x * (w.1 x) ^ 2) from funext fun x => by ring]
    rw [integral_const_mul]
    ring
  have hQsmul : ∀ (t : ℝ) (w : Amb n), Q (t • w) = t ^ 2 * Q w := by
    intro t w
    have hJ : J n U (t • w.1) = t ^ 2 * J n U w.1 := by
      unfold J
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul t w.1] with x hx
      rw [hx]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Q, Prod.smul_fst, Prod.smul_snd, norm_smul, hJ, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    ring
  have hQ0 : Q 0 = 0 := by simpa using hQsmul 0 0
  have hneg : ∀ w ∈ W, w ≠ 0 → Q w < 0 := by
    intro w hw hw0
    obtain ⟨hi, hq⟩ := hWq w hw
    have hle : ∫ x, -(U x * (w.1 x) ^ 2) ≤ ∫ x, V x * (w.1 x) ^ 2 := by
      apply integral_mono (hJi w.1).neg hi
      intro x
      have := hUV x
      have h2 : 0 ≤ (w.1 x) ^ 2 := sq_nonneg _
      simp only [Pi.neg_apply]
      nlinarith
    rw [integral_neg] at hle
    have hq' : ‖w.2‖ ^ 2 + ∫ x, V x * (w.1 x) ^ 2 ≤ 0 := hq
    have h2ne : w.2 ≠ 0 := by
      intro h2
      apply hw0
      have h1 : w.1 = 0 := by simpa [h2] using hS w (hWs hw)
      exact Prod.ext h1 h2
    have hpos : 0 < ‖w.2‖ := norm_pos_iff.mpr h2ne
    have hp2 : 0 < ‖w.2‖ ^ 2 := by positivity
    have hJge : ‖w.2‖ ^ 2 ≤ J n U w.1 := by unfold J; linarith
    show ‖w.2‖ ^ 2 - (1 + ε) * J n U w.1 < 0
    nlinarith [mul_pos hε hp2, mul_le_mul_of_nonneg_left hJge hε.le]
  set k := Module.finrank ℝ W with hk
  let b := Module.finBasis ℝ W
  let g₀ : Fin k → Amb n := fun i => (b i : Amb n)
  let Φ : (Fin k → Amb n) × (Fin k → ℝ) → ℝ := fun p => Q (∑ i, p.2 i • p.1 i)
  have hΦc : Continuous Φ :=
    hQc.comp (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst))
  let K := Metric.sphere (0 : Fin k → ℝ) 1
  have hK : IsCompact K := isCompact_sphere 0 1
  have hK0 : ∀ c ∈ K, c ≠ 0 := by
    intro c hc h
    simp [K, h] at hc
  have hbase : ∀ c ∈ K, Φ (g₀, c) < 0 := by
    intro c hc
    have hsum : (∑ i, c i • g₀ i) = ((∑ i, c i • b i : W) : Amb n) := by simp [g₀]
    show Q (∑ i, c i • g₀ i) < 0
    rw [hsum]
    apply hneg _ (Submodule.coe_mem _)
    intro h0
    have h0' : (∑ i, c i • b i) = 0 := by exact_mod_cast h0
    have := (Fintype.linearIndependent_iff.mp b.linearIndependent) c h0'
    exact hK0 c hc (funext this)
  have hev : ∀ᶠ g in 𝓝 g₀, ∀ c ∈ K, Φ (g, c) < 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro c hc
    exact (hΦc.tendsto (g₀, c)).eventually_lt_const (hbase c hc)
  have hcl : g₀ ∈ closure (Set.pi Set.univ fun _ : Fin k => testGraphs n) := by
    rw [closure_pi_set]
    intro i _
    exact hWs (b i).2
  obtain ⟨g, hgev, hgT⟩ := (hev.and_frequently (mem_closure_iff_frequently.mp hcl)).exists
  have hsum_neg : ∀ c : Fin k → ℝ, c ≠ 0 → Q (∑ i, c i • g i) < 0 := by
    intro c hc
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hc'K : ‖c‖⁻¹ • c ∈ K := by
      simp [K, norm_smul, hcn.ne']
    have h1 := hgev _ hc'K
    have : (∑ i, c i • g i) = ‖c‖ • ∑ i, (‖c‖⁻¹ • c) i • g i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [mul_inv_cancel_left₀ hcn.ne']
    rw [this, hQsmul]
    exact mul_neg_of_pos_of_neg (by positivity) h1
  have hli : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra h
    push Not at h
    have hc0 : c ≠ 0 := by
      obtain ⟨i, hi⟩ := h
      exact fun h' => hi (by simp [h'])
    have := hsum_neg c hc0
    rw [hc, hQ0] at this
    exact lt_irrefl _ this
  have hW'le : Submodule.span ℝ (Set.range g) ≤ TG n := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hgT i (Set.mem_univ i)
  have hfr : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) = k := by
    rw [finrank_span_eq_card hli]
    simp
  refine le_iSup_of_le (Submodule.span ℝ (Set.range g)) ?_
  refine le_iSup_of_le (FiniteDimensional.span_of_finite ℝ (Set.finite_range g)) ?_
  refine le_iSup_of_le (fun w hw => subset_closure (hW'le hw)) ?_
  refine le_iSup_of_le ?_ (by rw [hfr])
  intro w hw
  have hwT : w ∈ testGraphs n := hW'le hw
  obtain ⟨φ, hφ, hs, h1, h2⟩ := hwT
  refine ⟨?_, ?_, ?_⟩
  · exact (memLp_congr_ae h1).mpr (hφ.continuous.memLp_of_hasCompactSupport hs)
  · exact ((hJi w.1).const_mul (-(1 + ε))).congr (ae_of_all _ fun x => by simp only []; ring)
  · rw [hQform]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
    by_cases hc : c = 0
    · simp [hc, hQ0]
    · exact (hsum_neg c hc).le

end OMA.P_mo_357298

open OMA.P_mo_357298

theorem OMA.solution : type_of% @OMA.S_mo_357298.main := by
  intro n hn C
  constructor
  · intro hL V hVm hVi
    have hU0 : ∀ x, 0 ≤ max (-V x) 0 := fun x => le_max_right _ _
    have hUV : ∀ x, -(max (-V x) 0) ≤ V x := fun x => neg_le.mpr (le_max_left _ _)
    have hUm : Measurable fun x => max (-V x) 0 := hVm.neg.max measurable_const
    have hU : MemLp (fun x => max (-V x) 0) (qE n) volume := by
      have hne : ((qE n : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
        rw [Ne, ENNReal.coe_eq_zero]
        apply ne0
        rw [qE_coe]
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      refine (integrable_norm_rpow_iff hUm.aestronglyMeasurable hne ENNReal.coe_ne_top).mp ?_
      refine hVi.congr (ae_of_all _ fun x => ?_)
      simp only []
      rw [ENNReal.coe_toReal, qE_coe, Real.norm_of_nonneg (hU0 x)]
    have hmain : ∀ W : Submodule ℝ (Amb n), FiniteDimensional ℝ W →
        (W : Set (Amb n)) ⊆ homSobolev n →
        (∀ w ∈ W, Integrable (fun x => V x * (w.1 x) ^ 2) ∧ qForm n V w ≤ 0) →
        ((Module.finrank ℝ W : ℕ∞) : ℝ≥0∞) ≤
          ENNReal.ofReal (C * ∫ x, (max (-V x) 0) ^ ((n : ℝ) / 2)) := by
      intro W hWf hWs hWq
      set I := ∫ x, (max (-V x) 0) ^ ((n : ℝ) / 2) with hI
      have hε : ∀ ε : ℝ, 0 < ε → ((Module.finrank ℝ W : ℕ∞) : ℝ≥0∞) ≤
          ENNReal.ofReal (C * ((1 + ε) ^ ((n : ℝ) / 2) * I)) := by
        intro ε hε
        have h1 := perturb n hn V (fun x => max (-V x) 0) hUV hU ε hε W hWf hWs hWq
        have hV'm : Measurable fun x => (-(1 + ε)) * max (-V x) 0 := measurable_const.mul hUm
        have hV'eq : (fun x => (max (-((-(1 + ε)) * max (-V x) 0)) 0) ^ ((n : ℝ) / 2)) =
            fun x => (1 + ε) ^ ((n : ℝ) / 2) * (max (-V x) 0) ^ ((n : ℝ) / 2) := by
          funext x
          have : max (-((-(1 + ε)) * max (-V x) 0)) 0 = (1 + ε) * max (-V x) 0 := by
            rw [max_eq_left (by nlinarith [hU0 x])]
            ring
          rw [this, Real.mul_rpow (by linarith) (hU0 x)]
        have h2 := hL (fun x => (-(1 + ε)) * max (-V x) 0) hV'm (by
          rw [hV'eq]
          exact hVi.const_mul _)
        rw [hV'eq, integral_const_mul] at h2
        exact (ENat.toENNReal_le.mpr h1).trans h2
      by_cases hk : Module.finrank ℝ W = 0
      · simp [hk]
      · have hk1 : (0 : ℝ) < Module.finrank ℝ W := by
          exact_mod_cast Nat.pos_of_ne_zero hk
        have hreal : ∀ ε : ℝ, 0 < ε →
            (Module.finrank ℝ W : ℝ) ≤ C * ((1 + ε) ^ ((n : ℝ) / 2) * I) := by
          intro ε hε'
          have := hε ε hε'
          rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at this
          rcases (ENNReal.ofReal_le_ofReal_iff').mp this with h | h
          · exact h
          · linarith
        have hlim : Tendsto (fun ε : ℝ => C * ((1 + ε) ^ ((n : ℝ) / 2) * I)) (𝓝[>] 0)
            (𝓝 (C * ((1 + 0) ^ ((n : ℝ) / 2) * I))) := by
          apply Tendsto.mono_left _ nhdsWithin_le_nhds
          exact (((tendsto_const_nhds.add tendsto_id).rpow_const
            (Or.inl (by norm_num))).mul_const I).const_mul C
        have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => hreal ε hε)
        simp only [add_zero, Real.one_rpow, one_mul] at this
        rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal this
    unfold countEigRes
    simp only [ENat.toENNReal_iSup]
    exact iSup_le fun W => iSup_le fun hWf => iSup_le fun hWs => iSup_le fun hWq =>
      hmain W hWf hWs hWq
  · intro hR V hVm hVi
    refine le_trans ?_ (hR V hVm hVi)
    apply ENat.toENNReal_le.mpr
    unfold countEig countEigRes
    refine iSup_mono fun W => iSup_mono fun _ => iSup_mono fun _ => ?_
    exact iSup_mono' fun h => ⟨fun w hw => (h w hw).2, le_rfl⟩
