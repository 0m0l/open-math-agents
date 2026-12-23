import OMAStatements.S_mo_456991
import Mathlib

namespace OMA.MO456991
open OMA.S_mo_456991 MeasureTheory Filter Topology
open scoped BoundedContinuousFunction NNReal

section gen
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

lemma integrable_bdd (f : X → ℝ) (hf : LipschitzWith 1 f) (C : ℝ) (hC : ∀ x, |f x| ≤ C)
    (ν : Measure X) [IsFiniteMeasure ν] : Integrable f ν :=
  Integrable.of_bound hf.continuous.aestronglyMeasurable C
    (Eventually.of_forall (fun x => by rw [Real.norm_eq_abs]; exact hC x))

/-- Linearity of the signed integral in the measure, for bounded Lipschitz integrands. -/
lemma sInt_sub (s₁ s₂ : SignedMeasure X) (f : X → ℝ) (hf : LipschitzWith 1 f) (C : ℝ)
    (hC : ∀ x, |f x| ≤ C) : sInt (s₁ - s₂) f = sInt s₁ f - sInt s₂ f := by
  have I : ∀ (ν : Measure X) [IsFiniteMeasure ν], Integrable f ν :=
    fun ν _ => integrable_bdd f hf C hC ν
  have h1 := SignedMeasure.toSignedMeasure_toJordanDecomposition (s₁ - s₂)
  have h2 := SignedMeasure.toSignedMeasure_toJordanDecomposition s₁
  have h3 := SignedMeasure.toSignedMeasure_toJordanDecomposition s₂
  simp only [JordanDecomposition.toSignedMeasure] at h1 h2 h3
  have key : ((s₁ - s₂).toJordanDecomposition.posPart + s₁.toJordanDecomposition.negPart
        + s₂.toJordanDecomposition.posPart).toSignedMeasure
      = ((s₁ - s₂).toJordanDecomposition.negPart + s₁.toJordanDecomposition.posPart
        + s₂.toJordanDecomposition.negPart).toSignedMeasure := by
    rw [Measure.toSignedMeasure_add, Measure.toSignedMeasure_add, Measure.toSignedMeasure_add,
      Measure.toSignedMeasure_add]
    have h4 : (s₁ - s₂).toJordanDecomposition.posPart.toSignedMeasure
        - (s₁ - s₂).toJordanDecomposition.negPart.toSignedMeasure
        = (s₁.toJordanDecomposition.posPart.toSignedMeasure
            - s₁.toJordanDecomposition.negPart.toSignedMeasure)
          - (s₂.toJordanDecomposition.posPart.toSignedMeasure
            - s₂.toJordanDecomposition.negPart.toSignedMeasure) := by
      rw [h1, h2, h3]
    rw [← sub_eq_zero] at h4 ⊢
    rw [← h4]
    abel
  have key' := (Measure.toSignedMeasure_eq_toSignedMeasure_iff).mp key
  have e1 : ∫ x, f x ∂((s₁ - s₂).toJordanDecomposition.posPart + s₁.toJordanDecomposition.negPart
        + s₂.toJordanDecomposition.posPart)
      = ∫ x, f x ∂(s₁ - s₂).toJordanDecomposition.posPart
        + ∫ x, f x ∂s₁.toJordanDecomposition.negPart
        + ∫ x, f x ∂s₂.toJordanDecomposition.posPart := by
    rw [integral_add_measure (I _) (I _), integral_add_measure (I _) (I _)]
  have e2 : ∫ x, f x ∂((s₁ - s₂).toJordanDecomposition.negPart + s₁.toJordanDecomposition.posPart
        + s₂.toJordanDecomposition.negPart)
      = ∫ x, f x ∂(s₁ - s₂).toJordanDecomposition.negPart
        + ∫ x, f x ∂s₁.toJordanDecomposition.posPart
        + ∫ x, f x ∂s₂.toJordanDecomposition.negPart := by
    rw [integral_add_measure (I _) (I _), integral_add_measure (I _) (I _)]
  rw [key'] at e1
  unfold sInt
  linarith

lemma innerRegular_dirac (a : X) : (Measure.dirac a).InnerRegular := by
  constructor
  intro U hU r hr
  by_cases ha : a ∈ U
  · refine ⟨{a}, Set.singleton_subset_iff.mpr ha, isCompact_singleton, ?_⟩
    rwa [Measure.dirac_apply_of_mem (Set.mem_singleton a), ← Measure.dirac_apply_of_mem ha]
  · rw [Measure.dirac_apply' a hU, Set.indicator_of_notMem ha] at hr
    simp at hr

/-- The Jordan decomposition `c δ_a - c δ_b`. -/
noncomputable def jd (a b : X) (hab : a ≠ b) (c : ℝ≥0) : JordanDecomposition X where
  posPart := c • Measure.dirac a
  negPart := c • Measure.dirac b
  mutuallySingular := by
    refine ⟨{b}, measurableSet_singleton b, ?_, ?_⟩
    · simp [Measure.dirac_apply' a (measurableSet_singleton b), hab]
    · simp [Measure.dirac_apply' b (measurableSet_singleton b).compl]

/-- The signed measure `c (δ_a - δ_b)`. -/
noncomputable def uu (a b : X) (hab : a ≠ b) (c : ℝ≥0) : SignedMeasure X :=
  (jd a b hab c).toSignedMeasure

lemma uu_jd (a b : X) (hab : a ≠ b) (c : ℝ≥0) :
    (uu a b hab c).toJordanDecomposition = jd a b hab c :=
  JordanDecomposition.toJordanDecomposition_toSignedMeasure _

lemma sInt_uu (a b : X) (hab : a ≠ b) (c : ℝ≥0) (f : X → ℝ) :
    sInt (uu a b hab c) f = c * f a - c * f b := by
  unfold sInt
  rw [uu_jd]
  simp only [jd]
  rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp [NNReal.smul_def]

lemma uu_mem (a b : X) (hab : a ≠ b) (c : ℝ≥0) (x₀ : X) (h2c : 2 * (c : ℝ) ≤ 1)
    (hmom : (c : ℝ) * dist a x₀ + c * dist b x₀ ≤ 1) : uu a b hab c ∈ M x₀ := by
  have hc2 : (c : ENNReal) + c ≤ 1 := by
    have : ((c + c : ℝ≥0) : ENNReal) ≤ ((1 : ℝ≥0) : ENNReal) := by
      rw [ENNReal.coe_le_coe]
      have : ((c + c : ℝ≥0) : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold SignedMeasure.totalVariation
    rw [uu_jd]
    simp only [jd]
    have := innerRegular_dirac a
    have := innerRegular_dirac b
    infer_instance
  · unfold uu JordanDecomposition.toSignedMeasure
    simp [jd, measureReal_def]
  · unfold SignedMeasure.totalVariation
    rw [uu_jd]
    simp only [jd]
    simpa using hc2
  · unfold SignedMeasure.totalVariation
    rw [uu_jd]
    simp only [jd]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac]
    have h1 : (c • ENNReal.ofReal (dist a x₀) + c • ENNReal.ofReal (dist b x₀) : ENNReal)
        = ENNReal.ofReal ((c : ℝ) * dist a x₀ + c * dist b x₀) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      simp [ENNReal.smul_def]
    rw [h1]
    exact ENNReal.ofReal_le_one.mpr hmom

/-- A sequence in `M` without KR-Cauchy subsequences refutes compactness. -/
lemma not_compact (x₀ : X) (u : ℕ → SignedMeasure X) (hu : ∀ n, u n ∈ M x₀)
    (hsep : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ A : ℕ, ∃ n ≥ A, ∃ m ≥ A, ∃ f : X → ℝ,
      LipschitzWith 1 f ∧ f x₀ = 0 ∧ (∃ C, ∀ x, |f x| ≤ C) ∧
      1 / 4 ≤ sInt (u (φ n)) f - sInt (u (φ m)) f) : ¬ KRCompact X x₀ := by
  intro h
  obtain ⟨μ, -, φ, hφ, hlim⟩ := h u hu
  have hpos : (0 : EReal) < ((1 / 16 : ℝ) : EReal) := by
    exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 16)
  have hev := (tendsto_order.mp hlim).2 _ hpos
  obtain ⟨A, hA⟩ := eventually_atTop.mp hev
  obtain ⟨n, hn, m, hm, f, hf, hf0, ⟨C, hC⟩, hsepf⟩ := hsep φ hφ A
  have b1 : sInt (u (φ n)) f - sInt μ f < 1 / 16 := by
    have h1 : ((sInt (u (φ n) - μ) f : ℝ) : EReal) ≤ KR x₀ (u (φ n) - μ) :=
      le_iSup (fun g : {f : X → ℝ // LipschitzWith 1 f ∧ f x₀ = 0} =>
        ((sInt (u (φ n) - μ) g.1 : ℝ) : EReal)) ⟨f, hf, hf0⟩
    have h2 := lt_of_le_of_lt h1 (hA n hn)
    rw [EReal.coe_lt_coe_iff] at h2
    rwa [sInt_sub _ _ f hf C hC] at h2
  have b2 : sInt μ f - sInt (u (φ m)) f < 1 / 16 := by
    have hnf : LipschitzWith 1 (fun x => - f x) := hf.neg
    have hnC : ∀ x, |(fun x => - f x) x| ≤ C := by
      intro x; simpa using hC x
    have h1 : ((sInt (u (φ m) - μ) (fun x => - f x) : ℝ) : EReal) ≤ KR x₀ (u (φ m) - μ) :=
      le_iSup (fun g : {f : X → ℝ // LipschitzWith 1 f ∧ f x₀ = 0} =>
        ((sInt (u (φ m) - μ) g.1 : ℝ) : EReal)) ⟨fun x => - f x, hnf, by simp [hf0]⟩
    have h2 := lt_of_le_of_lt h1 (hA m hm)
    rw [EReal.coe_lt_coe_iff] at h2
    rw [sInt_sub _ _ _ hnf C hnC] at h2
    have e : ∀ s : SignedMeasure X, sInt s (fun x => - f x) = - sInt s f := by
      intro s
      unfold sInt
      rw [integral_neg, integral_neg]
      ring
    rw [e, e] at h2
    linarith
  linarith

end gen

/-- The measures `(δ_{n+2} - δ_0) / (n+2)` on the real line. -/
noncomputable def uR (n : ℕ) : SignedMeasure ℝ :=
  uu ((n : ℝ) + 2) 0 (by positivity) (1 / ((n : ℝ≥0) + 2))

lemma coe_c (n : ℕ) : ((1 / ((n : ℝ≥0) + 2) : ℝ≥0) : ℝ) = 1 / ((n : ℝ) + 2) := by
  push_cast; rfl

lemma coe_half : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by
  push_cast; rfl

lemma not_compact_real : ¬ KRCompact ℝ 0 := by
  apply not_compact 0 uR
  · intro n
    apply uu_mem
    · have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
      rw [coe_c]
      rw [mul_one_div, div_le_one (by positivity)]
      exact h
    · rw [coe_c]
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [dist_self, Real.dist_eq, sub_zero, abs_of_pos hp, mul_zero, add_zero,
        one_div_mul_cancel hp.ne']
  · intro φ hφ A
    have hmA : φ (2 * φ A + 2 + A) ≥ 2 * φ A + 2 + A := hφ.id_le _
    refine ⟨A, le_refl A, 2 * φ A + 2 + A, by omega, fun x => min ‖x‖ ((φ A : ℝ) + 2),
      lipschitzWith_one_norm.min_const _, ?_, ⟨(φ A : ℝ) + 2, ?_⟩, ?_⟩
    · have : (0 : ℝ) ≤ (φ A : ℝ) + 2 := by positivity
      simp [this]
    · intro x
      have h0 : (0 : ℝ) ≤ (φ A : ℝ) + 2 := by positivity
      rw [abs_of_nonneg (le_min (norm_nonneg x) h0)]
      exact min_le_right _ _
    · unfold uR
      rw [sInt_uu, sInt_uu]
      have hpA : (0 : ℝ) < (φ A : ℝ) + 2 := by positivity
      have hpm : (0 : ℝ) < (φ (2 * φ A + 2 + A) : ℝ) + 2 := by positivity
      have hge : 2 * ((φ A : ℝ) + 2) ≤ (φ (2 * φ A + 2 + A) : ℝ) + 2 := by
        have : (2 * φ A + 2 + A : ℕ) ≤ φ (2 * φ A + 2 + A) := hmA
        have h' : ((2 * φ A + 2 + A : ℕ) : ℝ) ≤ (φ (2 * φ A + 2 + A) : ℝ) := by exact_mod_cast this
        push_cast at h'
        have := Nat.cast_nonneg (α := ℝ) A
        linarith
      rw [coe_c, coe_c]
      simp only [norm_zero]
      rw [Real.norm_of_nonneg hpA.le, Real.norm_of_nonneg hpm.le, min_self,
        min_eq_left (by positivity : (0 : ℝ) ≤ (φ A : ℝ) + 2),
        min_eq_right (by linarith : (φ A : ℝ) + 2 ≤ (φ (2 * φ A + 2 + A) : ℝ) + 2)]
      have h1 : 1 / ((φ A : ℝ) + 2) * ((φ A : ℝ) + 2) = 1 := one_div_mul_cancel hpA.ne'
      have h2 : 1 / ((φ (2 * φ A + 2 + A) : ℝ) + 2) * ((φ A : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_mul_eq_div, div_le_iff₀ hpm]
        linarith
      rw [h1]
      linarith

/-- The indicator sequences in the space of bounded sequences. -/
noncomputable def ev (n : ℕ) : ℕ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun k => if k = n then 1 else 0) 1
    (by intro x; split_ifs <;> simp)

lemma ev_apply (n k : ℕ) : ev n k = if k = n then 1 else 0 := rfl

lemma ev_mem (n : ℕ) : ev n ∈ Metric.closedBall (0 : ℕ →ᵇ ℝ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, BoundedContinuousFunction.norm_le zero_le_one]
  intro x
  rw [ev_apply]
  split_ifs <;> simp

lemma not_compact_ball : ¬ (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E],
    KRCompact (Metric.closedBall (0 : E) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩) := by
  intro h
  let _ : MeasurableSpace (ℕ →ᵇ ℝ) := borel _
  have : BorelSpace (ℕ →ᵇ ℝ) := ⟨rfl⟩
  have h' := h (ℕ →ᵇ ℝ)
  revert h'
  have hne : ∀ n, (⟨ev n, ev_mem n⟩ : Metric.closedBall (0 : ℕ →ᵇ ℝ) 1)
      ≠ ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
    intro n hn
    have h1 := congrArg (fun x : Metric.closedBall (0 : ℕ →ᵇ ℝ) 1 => (x.1 : ℕ →ᵇ ℝ) n) hn
    simp [ev_apply] at h1
  apply not_compact _ (fun n => uu ⟨ev n, ev_mem n⟩ ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (hne n) (1 / 2))
  · intro n
    apply uu_mem
    · rw [coe_half]
      norm_num
    · rw [coe_half]
      rw [dist_self, Subtype.dist_eq]
      have := Metric.mem_closedBall.mp (ev_mem n)
      linarith
  · intro φ hφ A
    refine ⟨A, le_refl A, A + 1, by omega,
      fun x => (x.1 : ℕ →ᵇ ℝ) (φ A), ?_, ?_, ⟨1, ?_⟩, ?_⟩
    · apply LipschitzWith.mk_one
      intro x y
      rw [Subtype.dist_eq]
      exact BoundedContinuousFunction.dist_coe_le_dist (φ A)
    · rfl
    · intro x
      have h1 := BoundedContinuousFunction.norm_coe_le_norm (x.1 : ℕ →ᵇ ℝ) (φ A)
      have h2 := Metric.mem_closedBall.mp x.2
      rw [dist_zero_right] at h2
      rw [Real.norm_eq_abs] at h1
      linarith
    · rw [sInt_uu, sInt_uu]
      have hneq : φ A ≠ φ (A + 1) := (hφ (Nat.lt_succ_self A)).ne
      rw [coe_half]
      simp only [ev_apply, if_pos, if_neg hneq, BoundedContinuousFunction.coe_zero,
        Pi.zero_apply]
      norm_num

end OMA.MO456991

open OMA.S_mo_456991 OMA.MO456991 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_456991.main) := by
  rintro (h | h | h)
  · exact not_compact_real (h ℝ 0)
  · exact not_compact_ball h
  · exact not_compact_real (h ℝ)
