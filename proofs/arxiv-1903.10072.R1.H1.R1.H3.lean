import OMAReductions.R_arxiv_1903_10072_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open OMA.S_arxiv_1903_10072 (Time integrateTime SolvesItô exitTime payoff)

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H3

private theorem grid_n (H : ℝ≥0) (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0) * (H / ((2 ^ n : ℕ) : ℝ≥0)) = H := by
  have : ((2 ^ n : ℕ) : ℝ≥0) ≠ 0 := by positivity
  field_simp

private theorem mesh (H : ℝ≥0) :
    Filter.Tendsto (fun n : ℕ => ((H / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (H : ℝ)
  rw [mul_zero] at h1
  refine h1.congr fun n => ?_
  push_cast
  rw [one_div, inv_pow]; rfl

private theorem uc {f : ℝ≥0 → ℝ} (hf : Continuous f) (s H : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ j < 2 ^ n, |f (s + (j + 1 : ℕ) * (H / ((2 ^ n : ℕ) : ℝ≥0))) -
      f (s + j * (H / ((2 ^ n : ℕ) : ℝ≥0)))| ≤ ε := by
  have h1 := (isCompact_Icc (a := s) (b := s + H)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at h1
  obtain ⟨η, hη, h2⟩ := h1 ε he
  filter_upwards [(mesh H).eventually (gt_mem_nhds hη)] with n hn j hj
  have g := grid_n H n
  set δ := H / ((2 ^ n : ℕ) : ℝ≥0) with hδ
  have b : ∀ k : ℕ, k ≤ 2 ^ n → s + k * δ ∈ Set.Icc s (s + H) := fun k hk => by
    refine ⟨le_self_add, ?_⟩
    conv_rhs => rw [← g]
    gcongr
  have h3 := h2 _ (b (j + 1) hj) _ (b j hj.le) (by
    rw [NNReal.dist_eq]
    push_cast
    rw [show (s : ℝ) + (j + 1) * δ - (s + j * δ) = δ by ring, abs_of_nonneg (NNReal.coe_nonneg δ)]
    exact hn)
  rw [Real.dist_eq] at h3
  exact h3.le

section disc
private theorem mslt {Ω : Type} {m0 : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {ω | |f ω| < c} := measurableSet_lt hf.abs measurable_const

private theorem msle {Ω : Type} {m0 : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {ω | |f ω| ≤ c} := measurableSet_le hf.abs measurable_const

variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Filtration ℕ m} {ξ : ℕ → Ω → ℝ}

private theorem msgt {Ω : Type} {m0 : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {ω | c < f ω} := measurableSet_lt measurable_const hf

private theorem msge {Ω : Type} {m0 : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {ω | c ≤ f ω} := measurableSet_le measurable_const hf

private theorem split {A S D : Set Ω} {φ : Ω → ℝ} {δ : ℝ} (hδ : 0 < δ) (hS : MeasurableSet S)
    (hφ : Integrable φ P)
    (h1 : δ * P.real ((A ∩ S) ∩ D) ≤ ∫ ω in A ∩ S, φ ω ∂P)
    (h2 : δ * P.real ((A \ S) ∩ D) ≤ ∫ ω in A \ S, φ ω ∂P) :
    δ * P.real (A ∩ D) ≤ ∫ ω in A, φ ω ∂P := by
  have e1 := integral_inter_add_sdiff (μ := P) (s := A) hS hφ.integrableOn
  have e2 : A ∩ D ⊆ ((A ∩ S) ∩ D) ∪ ((A \ S) ∩ D) := by
    rintro ω ⟨a, b⟩
    by_cases h : ω ∈ S
    · exact Or.inl ⟨⟨a, h⟩, b⟩
    · exact Or.inr ⟨⟨a, h⟩, b⟩
  have e3 : P.real (A ∩ D) ≤ P.real ((A ∩ S) ∩ D) + P.real ((A \ S) ∩ D) :=
    (measureReal_mono e2).trans (measureReal_union_le _ _)
  have := mul_le_mul_of_nonneg_left e3 hδ.le
  rw [mul_add] at this
  linarith

private theorem swap (hξ : Martingale ξ G P) {i j : ℕ} (hij : i ≤ j) {A : Set Ω}
    (hA : MeasurableSet[G i] A) {r : Ω → ℝ} (hr : Integrable r P) (σ : ℝ) :
    ∫ ω in A, (1 - σ * ξ i ω + r ω) ∂P = ∫ ω in A, (1 - σ * ξ j ω + r ω) ∂P := by
  have h1 := hξ.setIntegral_eq hij hA
  have key : ∀ k, ∫ ω in A, (1 - σ * ξ k ω + r ω) ∂P =
      (∫ ω in A, (1 + r ω) ∂P) - σ * ∫ ω in A, ξ k ω ∂P := fun k => by
    rw [← integral_const_mul, ← integral_sub]
    · exact integral_congr_ae (Filter.Eventually.of_forall fun ω => by beta_reduce; ring)
    · exact ((integrable_const 1).add hr).integrableOn
    · exact ((hξ.integrable k).const_mul σ).integrableOn
  rw [key, key, h1]

private theorem ruinL (hξ : Martingale ξ G P) {δ η σ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (hσ : |σ| = 1) {n : ℕ} {C : Set Ω} (mC : MeasurableSet C)
    (hC : ∀ k < n, ∀ ω, η < |ξ (k + 1) ω - ξ k ω| → ω ∈ C) (q : ℕ) :
    ∀ i, i + q = n → ∀ A : Set Ω, MeasurableSet[G i] A → (∀ ω ∈ A, |ξ i ω| < 1) →
      δ * P.real (A ∩ {ω | ∃ j, i ≤ j ∧ j ≤ n ∧ |ξ j ω| ≤ 1 - δ ∧
        ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1}) ≤
      ∫ ω in A, (1 - σ * ξ i ω + (η + C.indicator (fun ω => 1 + |ξ n ω|) ω)) ∂P := by
  set r : Ω → ℝ := fun ω => η + C.indicator (fun ω => 1 + |ξ n ω|) ω with hr
  have r0 : ∀ ω, η ≤ r ω := fun ω => le_add_of_nonneg_right
    (Set.indicator_nonneg (fun _ _ => by positivity) _)
  have ir : Integrable r P := (integrable_const η).add
    (((integrable_const (1 : ℝ)).add (hξ.integrable n).abs).indicator mC)
  have sx : ∀ k ω, σ * ξ k ω ≤ |ξ k ω| := fun k ω => by
    have := le_abs_self (σ * ξ k ω); rwa [abs_mul, hσ, one_mul] at this
  have ii : ∀ k, Integrable (fun ω => 1 - σ * ξ k ω + r ω) P := fun k =>
    ((integrable_const 1).sub ((hξ.integrable k).const_mul σ)).add ir
  have mm : ∀ k, StronglyMeasurable[G k] (ξ k) := fun k => hξ.1 k
  have mle : ∀ k c, MeasurableSet[G k] {ω | |ξ k ω| ≤ c} := fun k c =>
    msle (mm k).measurable c
  have mlt : ∀ k c, MeasurableSet[G k] {ω | |ξ k ω| < c} := fun k c =>
    mslt (mm k).measurable c
  induction q with
  | zero =>
    intro i hi A hA hA1
    have hin : i = n := by omega
    subst hin
    refine split hδ (G.le i _ (mle i (1 - δ))) (ii i) ?_ ?_
    · have mA := G.le i _ (hA.inter (mle i (1 - δ)))
      calc _ ≤ δ * P.real (A ∩ {ω | |ξ i ω| ≤ 1 - δ}) :=
            mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) hδ.le
        _ = ∫ ω in A ∩ {ω | |ξ i ω| ≤ 1 - δ}, δ ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := setIntegral_mono_on (integrable_const δ).integrableOn (ii i).integrableOn mA
            fun ω hω => by
              have h1 : |ξ i ω| ≤ 1 - δ := hω.2
              linarith [sx i ω, r0 ω]
    · have mA := G.le i _ (hA.diff (mle i (1 - δ)))
      have : (A \ {ω | |ξ i ω| ≤ 1 - δ}) ∩ {ω | ∃ j, i ≤ j ∧ j ≤ i ∧ |ξ j ω| ≤ 1 - δ ∧
        ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨-, a⟩, j, b, c, d, -⟩
        exact a (by rw [le_antisymm c b] at d; exact d)
      rw [this, measureReal_empty, mul_zero]
      exact setIntegral_nonneg mA fun ω hω => by
        linarith [sx i ω, r0 ω, hA1 ω hω.1]
  | succ q ih =>
    intro i hi A hA hA1
    refine split hδ (G.le i _ (mle i (1 - δ))) (ii i) ?_ ?_
    · have mA := G.le i _ (hA.inter (mle i (1 - δ)))
      calc _ ≤ δ * P.real (A ∩ {ω | |ξ i ω| ≤ 1 - δ}) :=
            mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_left) hδ.le
        _ = ∫ ω in A ∩ {ω | |ξ i ω| ≤ 1 - δ}, δ ∂P := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := setIntegral_mono_on (integrable_const δ).integrableOn (ii i).integrableOn mA
            fun ω hω => by
              have h1 : |ξ i ω| ≤ 1 - δ := hω.2
              linarith [sx i ω, r0 ω]
    · have hB : MeasurableSet[G i] (A \ {ω | |ξ i ω| ≤ 1 - δ}) := hA.diff (mle i (1 - δ))
      set B := A \ {ω | |ξ i ω| ≤ 1 - δ} with hBd
      have hB' : MeasurableSet[G (i + 1)] B := G.mono (Nat.le_succ i) _ hB
      rw [swap hξ (Nat.le_succ i) hB ir σ]
      refine split hδ (G.le (i + 1) _ (mlt (i + 1) 1)) (ii (i + 1)) ?_ ?_
      · refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hδ.le)
          (ih (i + 1) (by omega) (B ∩ {ω | |ξ (i + 1) ω| < 1}) (hB'.inter (mlt _ 1))
            fun ω hω => hω.2)
        rintro ω ⟨a, j, b, c, d, e⟩
        have hij : i ≠ j := by
          rintro rfl
          exact a.1.2 d
        exact ⟨a, j, by omega, c, d, fun k h1 h2 => e k (by omega) h2⟩
      · have hE : MeasurableSet[G (i + 1)] (B \ {ω | |ξ (i + 1) ω| < 1}) := hB'.diff (mlt _ 1)
        set E := B \ {ω | |ξ (i + 1) ω| < 1} with hEd
        have : E ∩ {ω | ∃ j, i ≤ j ∧ j ≤ n ∧ |ξ j ω| ≤ 1 - δ ∧
            ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨a, j, b, c, d, e⟩
          have hij : i ≠ j := by
            rintro rfl
            exact a.1.2 d
          exact a.2 (e (i + 1) (by omega) (by omega))
        rw [this, measureReal_empty, mul_zero]
        have mS : MeasurableSet[G (i + 1)] {ω | 1 + η < σ * ξ (i + 1) ω} :=
          msgt ((mm (i + 1)).measurable.const_mul σ) _
        rw [← integral_inter_add_sdiff (μ := P) (s := E) (G.le (i + 1) _ mS) (ii (i + 1)).integrableOn]
        refine add_nonneg ?_ ?_
        · rw [swap hξ (show i + 1 ≤ n by omega) (hE.inter mS) ir σ]
          refine setIntegral_nonneg (G.le _ _ (hE.inter mS)) fun ω hω => ?_
          have h1 : 1 + η < σ * ξ (i + 1) ω := hω.2
          have h2 : ω ∈ C := hC i (by omega) ω (by
            have h3 := sx i ω
            have h4 := hA1 ω hω.1.1.1
            have h5 : σ * (ξ (i + 1) ω - ξ i ω) ≤ |ξ (i + 1) ω - ξ i ω| := by
              have := le_abs_self (σ * (ξ (i + 1) ω - ξ i ω)); rwa [abs_mul, hσ, one_mul] at this
            linarith)
          simp only [r, Set.indicator_of_mem h2]
          linarith [sx n ω]
        · refine setIntegral_nonneg (G.le _ _ (hE.diff mS)) fun ω hω => ?_
          have h1 : σ * ξ (i + 1) ω ≤ 1 + η := not_lt.mp hω.2
          linarith [r0 ω]

private theorem ruinR (hξ : Martingale ξ G P) {κ δ η : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (hη : 0 < η)
    {n : ℕ} {C : Set Ω} (mC : MeasurableSet C)
    (hC : ∀ k < n, ∀ ω, η < |ξ (k + 1) ω - ξ k ω| → ω ∈ C) (q : ℕ) :
    ∀ i, i + q = n → ∀ A : Set Ω, MeasurableSet[G i] A →
      δ * P.real (A ∩ {ω | ∃ s j, i ≤ s ∧ s ≤ j ∧ j ≤ n ∧ 1 - κ ≤ |ξ s ω| ∧ |ξ j ω| ≤ 1 - δ ∧
        ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1}) ≤
      ∫ ω in A, (κ + (η + C.indicator (fun ω => 1 + |ξ n ω|) ω)) ∂P := by
  set r : Ω → ℝ := fun ω => η + C.indicator (fun ω => 1 + |ξ n ω|) ω with hr
  have r0 : ∀ ω, η ≤ r ω := fun ω => le_add_of_nonneg_right
    (Set.indicator_nonneg (fun _ _ => by positivity) _)
  have ir : Integrable r P := (integrable_const η).add
    (((integrable_const (1 : ℝ)).add (hξ.integrable n).abs).indicator mC)
  have ii : ∀ (σ : ℝ) k, Integrable (fun ω => 1 - σ * ξ k ω + r ω) P := fun σ k =>
    ((integrable_const 1).sub ((hξ.integrable k).const_mul σ)).add ir
  have ik : Integrable (fun ω => κ + r ω) P := (integrable_const κ).add ir
  have mm : ∀ k, StronglyMeasurable[G k] (ξ k) := fun k => hξ.1 k
  have mlt : ∀ k c, MeasurableSet[G k] {ω | |ξ k ω| < c} := fun k c =>
    mslt (mm k).measurable c
  -- the part of the event that starts close to the boundary
  have near : ∀ i, i ≤ n → ∀ A : Set Ω, MeasurableSet[G i] A →
      (∀ ω ∈ A, |ξ i ω| < 1 ∧ 1 - κ ≤ |ξ i ω|) →
      δ * P.real (A ∩ {ω | ∃ s j, i ≤ s ∧ s ≤ j ∧ j ≤ n ∧ 1 - κ ≤ |ξ s ω| ∧ |ξ j ω| ≤ 1 - δ ∧
        ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1}) ≤ ∫ ω in A, (κ + r ω) ∂P := by
    intro i hi A hA hA1
    have mp : MeasurableSet[G i] {ω | 0 ≤ ξ i ω} :=
      msge (mm i).measurable 0
    have one : ∀ σ : ℝ, |σ| = 1 → ∀ B : Set Ω, MeasurableSet[G i] B → B ⊆ A →
        (∀ ω ∈ B, σ * ξ i ω = |ξ i ω|) →
        δ * P.real (B ∩ {ω | ∃ s j, i ≤ s ∧ s ≤ j ∧ j ≤ n ∧ 1 - κ ≤ |ξ s ω| ∧ |ξ j ω| ≤ 1 - δ ∧
          ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1}) ≤ ∫ ω in B, (κ + r ω) ∂P := by
      intro σ hσ B hB hBA hs
      have h1 := ruinL hξ hδ hη hσ mC hC (n - i) i (by omega) B hB fun ω hω => (hA1 ω (hBA hω)).1
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hδ.le) (h1.trans ?_)
      · rintro ω ⟨a, s, j, b, c, d, -, e, g⟩
        exact ⟨a, j, by omega, d, e, g⟩
      · refine setIntegral_mono_on (ii σ i).integrableOn ik.integrableOn (G.le i _ hB) fun ω hω => ?_
        have := (hA1 ω (hBA hω)).2
        rw [hs ω hω]
        linarith
    refine split hδ (G.le i _ mp) ik ?_ ?_
    · exact one 1 (by norm_num) _ (hA.inter mp) Set.inter_subset_left fun ω hω => by
        rw [one_mul, abs_of_nonneg hω.2]
    · exact one (-1) (by norm_num) _ (hA.diff mp) Set.diff_subset fun ω hω => by
        rw [abs_of_neg (not_le.mp hω.2)]; ring
  have pos : ∀ B : Set Ω, MeasurableSet B → 0 ≤ ∫ ω in B, (κ + r ω) ∂P := fun B hB =>
    setIntegral_nonneg hB fun ω _ => by linarith [r0 ω]
  have all : ∀ i, i ≤ n → (∀ B : Set Ω, MeasurableSet[G i] B → (∀ ω ∈ B, |ξ i ω| < 1 - κ) →
      δ * P.real (B ∩ {ω | ∃ s j, i ≤ s ∧ s ≤ j ∧ j ≤ n ∧ 1 - κ ≤ |ξ s ω| ∧ |ξ j ω| ≤ 1 - δ ∧
        ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1}) ≤ ∫ ω in B, (κ + r ω) ∂P) →
      ∀ A : Set Ω, MeasurableSet[G i] A →
      δ * P.real (A ∩ {ω | ∃ s j, i ≤ s ∧ s ≤ j ∧ j ≤ n ∧ 1 - κ ≤ |ξ s ω| ∧ |ξ j ω| ≤ 1 - δ ∧
        ∀ k, i ≤ k → k ≤ j → |ξ k ω| < 1}) ≤ ∫ ω in A, (κ + r ω) ∂P := by
    intro i hi hlow A hA
    refine split hδ (G.le i _ (mlt i (1 - κ))) ik ?_ ?_
    · exact hlow _ (hA.inter (mlt i (1 - κ))) fun ω hω => hω.2
    refine split hδ (G.le i _ (mlt i 1)) ik ?_ ?_
    · exact near i hi _ ((hA.diff (mlt i (1 - κ))).inter (mlt i 1)) fun ω hω =>
        ⟨hω.2, not_lt.mp hω.1.2⟩
    · have hE := (hA.diff (mlt i (1 - κ))).diff (mlt i 1)
      refine le_of_eq_of_le ?_ (pos _ (G.le i _ hE))
      convert mul_zero δ
      convert measureReal_empty (μ := P)
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨a, s, j, b, c, d, -, -, g⟩
      exact a.2 (g i le_rfl (by omega))
  induction q with
  | zero =>
    intro i hi A hA
    refine all i (by omega) (fun B hB hB1 => ?_) A hA
    refine le_of_eq_of_le ?_ (pos _ (G.le i _ hB))
    convert mul_zero δ
    convert measureReal_empty (μ := P)
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨a, s, j, b, c, d, e, -, -⟩
    have : s = i := by omega
    rw [this] at e
    linarith [hB1 ω a]
  | succ q ih =>
    intro i hi A hA
    refine all i (by omega) (fun B hB hB1 => ?_) A hA
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hδ.le)
      (ih (i + 1) (by omega) B (G.mono (Nat.le_succ i) _ hB))
    rintro ω ⟨a, s, j, b, c, d, e, f, g⟩
    have : s ≠ i := by
      rintro rfl
      linarith [hB1 ω a]
    exact ⟨a, s, j, by omega, c, d, e, f, fun k h1 h2 => g k (by omega) h2⟩

end disc

private theorem lt_of_exit {Ω : Type} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (h : (t : ENNReal) < exitTime X ω) (u : ℝ≥0) (hu : u ≤ t) : |X u ω| < 1 := by
  by_contra hc
  have hle : exitTime X ω ≤ (u : ENNReal) := sInf_le ⟨u, rfl, not_lt.mp hc⟩
  exact absurd (hle.trans (ENNReal.coe_le_coe.mpr hu)) (not_le.mpr h)

private theorem floorg {N s : ℝ≥0} (hN : 0 < N) (n : ℕ) :
    ⌊s / (N / ((2 ^ n : ℕ) : ℝ≥0))⌋₊ * (N / ((2 ^ n : ℕ) : ℝ≥0)) ≤ s ∧
    (s : ℝ) - (⌊s / (N / ((2 ^ n : ℕ) : ℝ≥0))⌋₊ * (N / ((2 ^ n : ℕ) : ℝ≥0)) : ℝ≥0) ≤
      ((N / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) := by
  have h0 : 0 < N / ((2 ^ n : ℕ) : ℝ≥0) := div_pos hN (by positivity)
  set d := N / ((2 ^ n : ℕ) : ℝ≥0) with hd
  have a := Nat.floor_le (show 0 ≤ s / d from zero_le)
  have b := (Nat.lt_floor_add_one (s / d)).le
  rw [le_div_iff₀ h0] at a
  rw [div_le_iff₀ h0] at b
  refine ⟨a, ?_⟩
  have b' : (s : ℝ) ≤ ((⌊s / d⌋₊ : ℝ) + 1) * d := by exact_mod_cast b
  push_cast
  linarith

private theorem conv {x : ℝ≥0 → ℝ} (cx : Continuous x) {N : ℝ≥0} (hN : 0 < N) (s : ℝ≥0) :
    Filter.Tendsto (fun n : ℕ => x (⌊s / (N / ((2 ^ n : ℕ) : ℝ≥0))⌋₊ * (N / ((2 ^ n : ℕ) : ℝ≥0))))
      Filter.atTop (𝓝 (x s)) := by
  refine (cx.tendsto s).comp ?_
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (mesh N)
  obtain ⟨a, b⟩ := floorg (s := s) hN n
  rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr a))]
  exact b

private theorem horizon {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : Martingale X F P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) {κ δ e : ℝ} (hκ : 0 < κ) (he : 0 < e) (heδ : e < δ)
    {N : ℝ≥0} (hN : 0 < N) :
    P {ω | ∃ s t : ℝ≥0, s < t ∧ t ≤ N ∧ (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧
      |X t ω| ≤ 1 - δ} ≤ ENNReal.ofReal ((κ + 3 * e) / (δ - e)) := by
  let d : ℕ → ℝ≥0 := fun n => N / ((2 ^ n : ℕ) : ℝ≥0)
  have dN : ∀ n, ((2 ^ n : ℕ) : ℝ≥0) * d n = N := fun n => grid_n N n
  have d0 : ∀ n, 0 < d n := fun n => div_pos hN (by positivity)
  let C : ℕ → Set Ω := fun n => {ω | ∃ k < 2 ^ n, e < |X ((k + 1 : ℕ) * d n) ω - X (k * d n) ω|}
  have Xm : ∀ t, Measurable (X t) := fun t => ((hX.1 t).mono (F.le t)).measurable
  have mC : ∀ n, MeasurableSet (C n) := fun n => by
    have : C n = ⋃ k ∈ Finset.range (2 ^ n),
        {ω | e < |X ((k + 1 : ℕ) * d n) ω - X (k * d n) ω|} := by
      ext ω; simp [C]
    rw [this]
    exact Finset.measurableSet_biUnion _ fun k _ =>
      measurableSet_lt measurable_const ((Xm _).sub (Xm _)).abs
  have iN : Integrable (fun ω => 1 + |X N ω|) P := (integrable_const 1).add (hX.integrable N).abs
  have lim : Filter.Tendsto (fun n => ∫ ω, (C n).indicator (fun ω => 1 + |X N ω|) ω ∂P)
      Filter.atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := P)
      (F := fun n ω => (C n).indicator (fun ω => 1 + |X N ω|) ω) (f := fun _ => (0 : ℝ))
      (fun ω => 1 + |X N ω|) (fun n => (iN.indicator (mC n)).aestronglyMeasurable) iN
      (fun n => Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) _)]
        exact Set.indicator_le_self' (fun _ _ => by positivity) _) (by
        filter_upwards [hc] with ω cω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [uc cω 0 N he] with n hn
        rw [Set.indicator_of_notMem]
        rintro ⟨k, hk, hk'⟩
        have := hn k hk
        rw [zero_add, zero_add] at this
        exact absurd this (not_le.mpr hk'))
    simpa using this
  let D : ℕ → Set Ω := fun n => {ω | ∃ s j, 0 ≤ s ∧ s ≤ j ∧ j ≤ 2 ^ n ∧
    1 - (κ + e) ≤ |X ((s : ℕ) * d n) ω| ∧ |X ((j : ℕ) * d n) ω| ≤ 1 - (δ - e) ∧
        ∀ k : ℕ, 0 ≤ k → k ≤ j → |X (k * d n) ω| < 1}
  have bD : ∀ᶠ n in Filter.atTop, P (D n) ≤ ENNReal.ofReal ((κ + 3 * e) / (δ - e)) := by
    filter_upwards [lim.eventually (gt_mem_nhds he)] with n hn
    have tm : Monotone fun k : ℕ => (k : ℝ≥0) * d n := fun a b hab => by
      beta_reduce; gcongr
    let G : Filtration ℕ m := ⟨fun k => F (k * d n), fun a b hab => F.mono (tm hab), fun k => F.le _⟩
    have hξ : Martingale (fun (k : ℕ) ω => X (k * d n) ω) G P :=
      ⟨fun k => hX.1 _, fun a b hab => hX.2 _ _ (tm hab)⟩
    have key := ruinR hξ (κ := κ + e) (δ := δ - e) (η := e) (by linarith) (by linarith) he
      (n := 2 ^ n) (mC n) (fun k hk ω h => ⟨k, hk, h⟩) (2 ^ n) 0 (by omega) Set.univ
      MeasurableSet.univ
    rw [Set.univ_inter, setIntegral_univ] at key
    simp only [dN] at key
    have eI : ∫ ω, (κ + e + (e + (C n).indicator (fun ω => 1 + |X N ω|) ω)) ∂P =
        κ + e + (e + ∫ ω, (C n).indicator (fun ω => 1 + |X N ω|) ω ∂P) := by
      have i2 := iN.indicator (mC n)
      have i1 : Integrable (fun ω => e + (C n).indicator (fun ω => 1 + |X N ω|) ω) P :=
        (integrable_const e).add i2
      rw [integral_add (integrable_const _) i1, integral_add (integrable_const _) i2]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [eI] at key
    rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ (by linarith), mul_comm]
    refine le_trans key ?_
    linarith
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp bD
  have sub : {ω | ∃ s t : ℝ≥0, s < t ∧ t ≤ N ∧ (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧
      |X t ω| ≤ 1 - δ} ≤ᵐ[P] ⋃ l : ℕ, ⋂ n ∈ Set.Ici l, D n := by
    filter_upwards [hc] with ω cω
    rintro ⟨s, t, h1, h2, h3, h4, h5⟩
    have a1 := (conv cω.abs hN s).eventually (lt_mem_nhds (show 1 - (κ + e) < |X s ω| by linarith))
    have a2 := (conv cω.abs hN t).eventually (gt_mem_nhds (show |X t ω| < 1 - (δ - e) by linarith))
    obtain ⟨l, hl⟩ := Filter.eventually_atTop.mp (a1.and a2)
    refine Set.mem_iUnion.mpr ⟨l, Set.mem_iInter₂.mpr fun n hn => ?_⟩
    obtain ⟨b1, b2⟩ := hl n hn
    have ft := (floorg (s := t) hN n).1
    refine ⟨⌊s / d n⌋₊, ⌊t / d n⌋₊, Nat.zero_le _, ?_, ?_, b1.le, b2.le, fun k _ hk => ?_⟩
    · exact Nat.floor_mono (by gcongr)
    · refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ (d0 n), dN]
      exact h2
    · refine lt_of_exit h3 _ (le_trans ?_ ft)
      change (k : ℝ≥0) * d n ≤ ⌊t / d n⌋₊ * d n
      gcongr
  refine (measure_mono_ae sub).trans ?_
  have mono : Monotone fun l : ℕ => ⋂ n ∈ Set.Ici l, D n := fun a b hab =>
    Set.biInter_subset_biInter_left (Set.Ici_subset_Ici.mpr hab)
  rw [mono.measure_iUnion]
  refine iSup_le fun l => ?_
  exact (measure_mono (Set.biInter_subset_of_mem (Set.mem_Ici.mpr (le_max_left l n0)))).trans
    (hn0 _ (le_max_right l n0))

private theorem fin : OMA.R_arxiv_1903_10072_R1_H1_R1.H3 := by
  intro Ω m P _ F X hX hx κ δ hκ hδ
  have hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω := hx.mono fun ω h => h.2
  have main : ∀ N : ℕ, P {ω | ∃ s t : ℝ≥0, s < t ∧ t ≤ ((N + 1 : ℕ) : ℝ≥0) ∧
      (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧ |X t ω| ≤ 1 - δ} ≤
      ENNReal.ofReal (κ / δ) := by
    intro N
    have lim : Filter.Tendsto (fun e : ℝ => ENNReal.ofReal ((κ + 3 * e) / (δ - e))) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (κ / δ))) := by
      have h1 : ContinuousAt (fun e : ℝ => (κ + 3 * e) / (δ - e)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hδ.ne')
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1.tendsto
      simp only [mul_zero, add_zero, sub_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with e he he'
    exact horizon hX hc hκ he he' (by positivity)
  have cov : {ω | ∃ s t : Time, s < t ∧ (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧
      |X t ω| ≤ 1 - δ} ⊆ ⋃ N : ℕ, {ω | ∃ s t : ℝ≥0, s < t ∧ t ≤ ((N + 1 : ℕ) : ℝ≥0) ∧
      (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧ |X t ω| ≤ 1 - δ} := by
    rintro ω ⟨s, t, h1, h2, h3, h4⟩
    obtain ⟨N, hN⟩ := exists_nat_ge t
    refine Set.mem_iUnion.mpr ⟨N, s, t, h1, hN.trans ?_, h2, h3, h4⟩
    exact_mod_cast Nat.le_succ N
  have mono : Monotone fun N : ℕ => {ω | ∃ s t : ℝ≥0, s < t ∧ t ≤ ((N + 1 : ℕ) : ℝ≥0) ∧
      (t : ENNReal) < exitTime X ω ∧ 1 - κ ≤ |X s ω| ∧ |X t ω| ≤ 1 - δ} := by
    rintro a b hab ω ⟨s, t, h1, h2, h3⟩
    refine ⟨s, t, h1, h2.trans ?_, h3⟩
    exact_mod_cast Nat.succ_le_succ hab
  refine (measure_mono cov).trans ?_
  rw [mono.measure_iUnion]
  exact iSup_le main

end OMA.P_arxiv_1903_10072_R1_H1_R1_H3

theorem OMA.solution : OMA.R_arxiv_1903_10072_R1_H1_R1.H3 :=
  OMA.P_arxiv_1903_10072_R1_H1_R1_H3.fin
