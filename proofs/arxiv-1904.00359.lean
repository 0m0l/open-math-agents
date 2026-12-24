import OMAStatements.S_arxiv_1904_00359

namespace Proof_arxiv_1904_00359

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_1904_00359

private lemma lintegral_mul_rpow_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {a a₁ a₂ : ℝ} (ha : 0 < a) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (heq : 1 / a₁ + 1 / a₂ = 1 / a)
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, (f x * g x) ^ a ∂μ) ^ (1 / a) ≤
      (∫⁻ x, f x ^ a₁ ∂μ) ^ (1 / a₁) * (∫⁻ x, g x ^ a₂ ∂μ) ^ (1 / a₂) := by
  have hconj : Real.HolderConjugate (a₁ / a) (a₂ / a) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div ha]
      have hlt : 1 / a₁ < 1 / a := by
        linarith [div_pos one_pos ha₂]
      exact (one_div_lt_one_div ha₁ ha).mp hlt
    · field_simp [ha.ne', ha₁.ne', ha₂.ne'] at heq ⊢
      linarith
  have hstep :
      ∫⁻ x, (f x * g x) ^ a ∂μ ≤
        (∫⁻ x, (f x ^ a) ^ (a₁ / a) ∂μ) ^ (1 / (a₁ / a)) *
        (∫⁻ x, (g x ^ a) ^ (a₂ / a) ∂μ) ^ (1 / (a₂ / a)) := by
    calc ∫⁻ x, (f x * g x) ^ a ∂μ
        = ∫⁻ x, f x ^ a * g x ^ a ∂μ := by
            congr 1; ext x; exact ENNReal.mul_rpow_of_nonneg _ _ ha.le
      _ ≤ (∫⁻ x, (f x ^ a) ^ (a₁ / a) ∂μ) ^ (1 / (a₁ / a)) *
          (∫⁻ x, (g x ^ a) ^ (a₂ / a) ∂μ) ^ (1 / (a₂ / a)) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj (hf.pow_const a) (hg.pow_const a)
  have h1 : ∀ x, (f x ^ a) ^ (a₁ / a) = f x ^ a₁ := fun x => by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ ha.ne']
  have h2 : ∀ x, (g x ^ a) ^ (a₂ / a) = g x ^ a₂ := fun x => by
    rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ ha.ne']
  simp_rw [h1, h2] at hstep
  calc (∫⁻ x, (f x * g x) ^ a ∂μ) ^ (1 / a)
      ≤ ((∫⁻ x, f x ^ a₁ ∂μ) ^ (1 / (a₁ / a)) *
         (∫⁻ x, g x ^ a₂ ∂μ) ^ (1 / (a₂ / a))) ^ (1 / a) :=
          ENNReal.rpow_le_rpow hstep (by positivity)
    _ = ((∫⁻ x, f x ^ a₁ ∂μ) ^ (1 / (a₁ / a))) ^ (1 / a) *
        ((∫⁻ x, g x ^ a₂ ∂μ) ^ (1 / (a₂ / a))) ^ (1 / a) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = (∫⁻ x, f x ^ a₁ ∂μ) ^ (1 / a₁) * (∫⁻ x, g x ^ a₂ ∂μ) ^ (1 / a₂) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [ha.ne', ha₁.ne', ha₂.ne']

private lemma tsum_mul_rpow_le {κ : Type*}
    {a a₁ a₂ : ℝ} (ha : 0 < a) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (heq : 1 / a₁ + 1 / a₂ = 1 / a)
    (f g w : κ → ℝ≥0∞) :
    (∑' k, (f k * g k) ^ a * w k) ^ (1 / a) ≤
      (∑' k, f k ^ a₁ * w k) ^ (1 / a₁) * (∑' k, g k ^ a₂ * w k) ^ (1 / a₂) := by
  let _ : MeasurableSpace κ := ⊤
  have _ : DiscreteMeasurableSpace κ := ⟨fun _ => trivial⟩
  let μ : Measure κ := Measure.count.withDensity w
  have hint : ∀ h : κ → ℝ≥0∞, ∫⁻ k, h k ∂μ = ∑' k, h k * w k := fun h => by
    rw [lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete, lintegral_count]
    congr 1; ext k; exact mul_comm (w k) (h k)
  have h := lintegral_mul_rpow_le μ ha ha₁ ha₂ heq (f := f) (g := g)
    (Measurable.of_discrete.aemeasurable) (Measurable.of_discrete.aemeasurable)
  simpa only [hint] using h

private lemma factor_complex (z : ℂ) {a a₁ a₂ : ℝ}
    (ha : 0 < a) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (heq : 1 / a₁ + 1 / a₂ = 1 / a) :
    let α : ℂ := if z = 0 then 0 else (z / (‖z‖ : ℂ)) * ((‖z‖ ^ (a / a₁) : ℝ) : ℂ)
    let β : ℂ := ((‖z‖ ^ (a / a₂) : ℝ) : ℂ)
    z = α * β ∧ ‖α‖ₑ = ‖z‖ₑ ^ (a / a₁) ∧ ‖β‖ₑ = ‖z‖ₑ ^ (a / a₂) := by
  intro α β
  have hsum : a / a₁ + a / a₂ = 1 := by
    have : a / a₁ + a / a₂ = a * (1 / a₁ + 1 / a₂) := by ring
    rw [this, heq]; field_simp [ha.ne']
  have hpos1 : 0 < a / a₁ := div_pos ha ha₁
  have hpos2 : 0 < a / a₂ := div_pos ha ha₂
  refine ⟨?_, ?_, ?_⟩
  · by_cases hz : z = 0
    · simp [α, β, hz, Real.zero_rpow hpos2.ne']
    · simp only [α, β, hz, ↓reduceIte]
      have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
      have hnc : ((‖z‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
      rw [mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hn, hsum, Real.rpow_one,
        div_mul_cancel₀ _ hnc]
  · by_cases hz : z = 0
    · simp [α, hz, ENNReal.zero_rpow_of_pos hpos1]
    · simp only [α, hz, ↓reduceIte]
      have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
      rw [← ofReal_norm, ← ofReal_norm, norm_mul, norm_div,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hn.le,
        Real.norm_of_nonneg (Real.rpow_nonneg hn.le _), div_self hn.ne', one_mul,
        ENNReal.ofReal_rpow_of_pos hn]
  · by_cases hz : z = 0
    · simp [β, hz, Real.zero_rpow hpos2.ne', ENNReal.zero_rpow_of_pos hpos2]
    · have hn : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
      simp only [β]
      rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hn.le _), ENNReal.ofReal_rpow_of_pos hn]

private lemma iSup_rpow_eq {κ : Type*} (f : κ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ k, f k) ^ r = ⨆ k, (f k) ^ r := by
  apply le_antisymm
  · calc (⨆ k, f k) ^ r
        ≤ ((⨆ k, (f k) ^ r) ^ (1 / r)) ^ r :=
          ENNReal.rpow_le_rpow (iSup_le fun k => by
            calc f k = (f k ^ r) ^ (1 / r) := by
                  rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
              _ ≤ (⨆ j, f j ^ r) ^ (1 / r) :=
                  ENNReal.rpow_le_rpow (le_iSup (fun j => f j ^ r) k) (by positivity)) hr.le
      _ = ⨆ k, (f k) ^ r := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
  · exact iSup_le fun k => ENNReal.rpow_le_rpow (le_iSup f k) hr.le

theorem solution :
    ∀ (Ω κ ι : Type) [MeasurableSpace Ω] [Countable κ]
      (σ : Measure Ω) (Γ : Ω → Set κ) (_hΓ : ∀ k : κ, MeasurableSet {ξ : Ω | k ∈ Γ ξ})
      (T : ι → Set κ) (w : κ → ℝ≥0∞) (σB : ι → ℝ≥0∞)
      (_hσB : ∀ i : ι, σB i ≠ 0 ∧ σB i ≠ ⊤)
      (p p₁ p₂ q q₁ q₂ : ℝ)
      (_hp : 0 < p) (_hp₁ : 0 < p₁) (_hp₂ : 0 < p₂)
      (_hq : 0 < q) (_hq₁ : 0 < q₁) (_hq₂ : 0 < q₂)
      (_hpeq : 1 / p₁ + 1 / p₂ = 1 / p)
      (_hqeq : 1 / q₁ + 1 / q₂ = 1 / q),
      (∀ α β : κ → ℂ,
        tentPInfQuasinorm σ Γ p (fun k => α k * β k) ≤
          tentPInfQuasinorm σ Γ p₁ α * tentPInfQuasinorm σ Γ p₂ β) ∧
      (∀ lam : κ → ℂ,
        tentPInfQuasinorm σ Γ p lam < ⊤ ↔
          ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
            tentPInfQuasinorm σ Γ p₁ α < ⊤ ∧ tentPInfQuasinorm σ Γ p₂ β < ⊤) ∧
      (∀ α β : κ → ℂ,
        tentInfQQuasinorm T w σB q (fun k => α k * β k) ≤
          tentInfQQuasinorm T w σB q₁ α * tentInfQQuasinorm T w σB q₂ β) ∧
      (∀ lam : κ → ℂ,
        tentInfQQuasinorm T w σB q lam < ⊤ ↔
          ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
            tentInfQQuasinorm T w σB q₁ α < ⊤ ∧ tentInfQQuasinorm T w σB q₂ β < ⊤) ∧
      (∀ α β : κ → ℂ,
        tentQuasinorm σ Γ p q (fun k => α k * β k) ≤
          tentQuasinorm σ Γ p₁ q₁ α * tentQuasinorm σ Γ p₂ q₂ β) := by
  classical
  intro Ω κ ι _ _ σ Γ hΓ T w σB hσB p p₁ p₂ q q₁ q₂ hp hp₁ hp₂ hq hq₁ hq₂ hpeq hqeq
  have hmeas_sup : ∀ c : κ → ℝ≥0∞,
      Measurable (fun ξ : Ω => ⨆ k : κ, if k ∈ Γ ξ then c k else 0) := fun c =>
    Measurable.iSup fun k => Measurable.ite (hΓ k) measurable_const measurable_const
  have h1 : ∀ α β : κ → ℂ,
      tentPInfQuasinorm σ Γ p (fun k => α k * β k) ≤
        tentPInfQuasinorm σ Γ p₁ α * tentPInfQuasinorm σ Γ p₂ β := by
    intro α β
    unfold tentPInfQuasinorm
    have hpt : ∀ ξ : Ω,
        (⨆ k : κ, if k ∈ Γ ξ then ‖α k * β k‖ₑ else 0) ≤
          (⨆ k : κ, if k ∈ Γ ξ then ‖α k‖ₑ else 0) *
          (⨆ k : κ, if k ∈ Γ ξ then ‖β k‖ₑ else 0) := by
      intro ξ
      refine iSup_le fun k => ?_
      split_ifs with hk
      · rw [enorm_mul]
        exact mul_le_mul' (le_iSup_of_le k (by simp [hk])) (le_iSup_of_le k (by simp [hk]))
      · exact zero_le
    calc (∫⁻ ξ, (⨆ k : κ, if k ∈ Γ ξ then ‖α k * β k‖ₑ else 0) ^ p ∂σ) ^ (1 / p)
        ≤ (∫⁻ ξ, ((⨆ k : κ, if k ∈ Γ ξ then ‖α k‖ₑ else 0) *
                  (⨆ k : κ, if k ∈ Γ ξ then ‖β k‖ₑ else 0)) ^ p ∂σ) ^ (1 / p) :=
            ENNReal.rpow_le_rpow
              (lintegral_mono fun ξ => ENNReal.rpow_le_rpow (hpt ξ) hp.le)
              (by positivity)
      _ ≤ (∫⁻ ξ, (⨆ k : κ, if k ∈ Γ ξ then ‖α k‖ₑ else 0) ^ p₁ ∂σ) ^ (1 / p₁) *
          (∫⁻ ξ, (⨆ k : κ, if k ∈ Γ ξ then ‖β k‖ₑ else 0) ^ p₂ ∂σ) ^ (1 / p₂) :=
            lintegral_mul_rpow_le σ hp hp₁ hp₂ hpeq
              (hmeas_sup _).aemeasurable (hmeas_sup _).aemeasurable
  have h2 : ∀ lam : κ → ℂ,
      tentPInfQuasinorm σ Γ p lam < ⊤ ↔
        ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
          tentPInfQuasinorm σ Γ p₁ α < ⊤ ∧ tentPInfQuasinorm σ Γ p₂ β < ⊤ := by
    intro lam
    constructor
    · intro hlam
      let α : κ → ℂ := fun k =>
        if lam k = 0 then 0 else (lam k / (‖lam k‖ : ℂ)) * ((‖lam k‖ ^ (p / p₁) : ℝ) : ℂ)
      let β : κ → ℂ := fun k => ((‖lam k‖ ^ (p / p₂) : ℝ) : ℂ)
      refine ⟨α, β, fun k => (factor_complex (lam k) hp hp₁ hp₂ hpeq).1, ?_, ?_⟩
      · have hα : ∀ k, ‖α k‖ₑ = ‖lam k‖ₑ ^ (p / p₁) :=
          fun k => (factor_complex (lam k) hp hp₁ hp₂ hpeq).2.1
        have hpos : 0 < p / p₁ := div_pos hp hp₁
        have heq_norm : tentPInfQuasinorm σ Γ p₁ α = (tentPInfQuasinorm σ Γ p lam) ^ (p / p₁) := by
          unfold tentPInfQuasinorm
          have hfn : ∀ ξ : Ω,
              (⨆ k : κ, if k ∈ Γ ξ then ‖α k‖ₑ else 0) ^ p₁ =
              (⨆ k : κ, if k ∈ Γ ξ then ‖lam k‖ₑ else 0) ^ p := by
            intro ξ
            have hite : ∀ k : κ,
                (if k ∈ Γ ξ then ‖α k‖ₑ else 0) =
                (if k ∈ Γ ξ then ‖lam k‖ₑ else 0) ^ (p / p₁) := fun k => by
              split_ifs <;> simp [hα k, ENNReal.zero_rpow_of_pos hpos]
            simp_rw [hite, ← iSup_rpow_eq _ hpos, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp₁.ne']
          simp_rw [hfn, ← ENNReal.rpow_mul]
          congr 1; field_simp [hp.ne', hp₁.ne']
        rw [heq_norm]
        exact ENNReal.rpow_lt_top_of_nonneg hpos.le hlam.ne
      · have hβ : ∀ k, ‖β k‖ₑ = ‖lam k‖ₑ ^ (p / p₂) :=
          fun k => (factor_complex (lam k) hp hp₁ hp₂ hpeq).2.2
        have hpos : 0 < p / p₂ := div_pos hp hp₂
        have heq_norm : tentPInfQuasinorm σ Γ p₂ β = (tentPInfQuasinorm σ Γ p lam) ^ (p / p₂) := by
          unfold tentPInfQuasinorm
          have hfn : ∀ ξ : Ω,
              (⨆ k : κ, if k ∈ Γ ξ then ‖β k‖ₑ else 0) ^ p₂ =
              (⨆ k : κ, if k ∈ Γ ξ then ‖lam k‖ₑ else 0) ^ p := by
            intro ξ
            have hite : ∀ k : κ,
                (if k ∈ Γ ξ then ‖β k‖ₑ else 0) =
                (if k ∈ Γ ξ then ‖lam k‖ₑ else 0) ^ (p / p₂) := fun k => by
              split_ifs <;> simp [hβ k, ENNReal.zero_rpow_of_pos hpos]
            simp_rw [hite, ← iSup_rpow_eq _ hpos, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp₂.ne']
          simp_rw [hfn, ← ENNReal.rpow_mul]
          congr 1; field_simp [hp.ne', hp₂.ne']
        rw [heq_norm]
        exact ENNReal.rpow_lt_top_of_nonneg hpos.le hlam.ne
    · rintro ⟨α, β, hfac, hα, hβ⟩
      have hlam : lam = fun k => α k * β k := funext hfac
      rw [hlam]
      exact lt_of_le_of_lt (h1 α β) (ENNReal.mul_lt_top hα hβ)
  have h3 : ∀ α β : κ → ℂ,
      tentInfQQuasinorm T w σB q (fun k => α k * β k) ≤
        tentInfQQuasinorm T w σB q₁ α * tentInfQQuasinorm T w σB q₂ β := by
    intro α β
    unfold tentInfQQuasinorm
    rw [iSup_rpow_eq _ (by positivity : 0 < 1 / q),
      iSup_rpow_eq _ (by positivity : 0 < 1 / q₁),
      iSup_rpow_eq _ (by positivity : 0 < 1 / q₂)]
    refine iSup_le fun i => ?_
    let wi : κ → ℝ≥0∞ := fun k => if k ∈ T i then w k else 0
    have hts : ∀ (r : ℝ) (f : κ → ℝ≥0∞),
        (∑' k : κ, if k ∈ T i then f k ^ r * w k else 0) = ∑' k : κ, f k ^ r * wi k :=
      fun r f => tsum_congr fun k => by simp only [wi]; split_ifs <;> simp
    have hhold := tsum_mul_rpow_le hq hq₁ hq₂ hqeq (fun k => ‖α k‖ₑ) (fun k => ‖β k‖ₑ) wi
    have hnum : (∑' k : κ, if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0) ^ (1 / q) ≤
        (∑' k : κ, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) ^ (1 / q₁) *
        (∑' k : κ, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) ^ (1 / q₂) := by
      simp_rw [enorm_mul]
      rw [hts q (fun k => ‖α k‖ₑ * ‖β k‖ₑ), hts q₁, hts q₂]
      exact hhold
    have hσ : σB i ^ (1 / q) = σB i ^ (1 / q₁) * σB i ^ (1 / q₂) := by
      rw [← ENNReal.rpow_add _ _ (hσB i).1 (hσB i).2, hqeq]
    rw [ENNReal.div_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q), hσ]
    have hdiv :
        ((∑' k : κ, if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0) ^ (1 / q)) /
          (σB i ^ (1 / q₁) * σB i ^ (1 / q₂)) ≤
        (((∑' k : κ, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) ^ (1 / q₁)) / σB i ^ (1 / q₁)) *
        (((∑' k : κ, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) ^ (1 / q₂)) / σB i ^ (1 / q₂)) := by
      calc _ ≤ (((∑' k : κ, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) ^ (1 / q₁)) *
                ((∑' k : κ, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) ^ (1 / q₂))) /
               (σB i ^ (1 / q₁) * σB i ^ (1 / q₂)) :=
              ENNReal.div_le_div_right hnum _
        _ = _ := by
              simp only [div_eq_mul_inv]
              rw [ENNReal.mul_inv (Or.inl (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (hσB i).1) (hσB i).2).ne')
                                  (Or.inl (ENNReal.rpow_lt_top_of_nonneg (by positivity) (hσB i).2).ne)]
              ac_rfl
    refine hdiv.trans ?_
    refine mul_le_mul' ?_ ?_
    · rw [← ENNReal.div_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q₁)]
      exact le_iSup (fun j => ((∑' k : κ, if k ∈ T j then ‖α k‖ₑ ^ q₁ * w k else 0) / σB j) ^ (1 / q₁)) i
    · rw [← ENNReal.div_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q₂)]
      exact le_iSup (fun j => ((∑' k : κ, if k ∈ T j then ‖β k‖ₑ ^ q₂ * w k else 0) / σB j) ^ (1 / q₂)) i
  have h4 : ∀ lam : κ → ℂ,
      tentInfQQuasinorm T w σB q lam < ⊤ ↔
        ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
          tentInfQQuasinorm T w σB q₁ α < ⊤ ∧ tentInfQQuasinorm T w σB q₂ β < ⊤ := by
    intro lam
    constructor
    · intro hlam
      let α : κ → ℂ := fun k =>
        if lam k = 0 then 0 else (lam k / (‖lam k‖ : ℂ)) * ((‖lam k‖ ^ (q / q₁) : ℝ) : ℂ)
      let β : κ → ℂ := fun k => ((‖lam k‖ ^ (q / q₂) : ℝ) : ℂ)
      refine ⟨α, β, fun k => (factor_complex (lam k) hq hq₁ hq₂ hqeq).1, ?_, ?_⟩
      · have hα : ∀ k, ‖α k‖ₑ ^ q₁ = ‖lam k‖ₑ ^ q := fun k => by
          rw [(factor_complex (lam k) hq hq₁ hq₂ hqeq).2.1, ← ENNReal.rpow_mul,
            div_mul_cancel₀ _ hq₁.ne']
        have hpos : 0 < q / q₁ := div_pos hq hq₁
        have heq_norm : tentInfQQuasinorm T w σB q₁ α = (tentInfQQuasinorm T w σB q lam) ^ (q / q₁) := by
          unfold tentInfQQuasinorm
          simp_rw [hα, ← ENNReal.rpow_mul]
          congr 1; field_simp [hq.ne', hq₁.ne']
        rw [heq_norm]
        exact ENNReal.rpow_lt_top_of_nonneg hpos.le hlam.ne
      · have hβ : ∀ k, ‖β k‖ₑ ^ q₂ = ‖lam k‖ₑ ^ q := fun k => by
          rw [(factor_complex (lam k) hq hq₁ hq₂ hqeq).2.2, ← ENNReal.rpow_mul,
            div_mul_cancel₀ _ hq₂.ne']
        have hpos : 0 < q / q₂ := div_pos hq hq₂
        have heq_norm : tentInfQQuasinorm T w σB q₂ β = (tentInfQQuasinorm T w σB q lam) ^ (q / q₂) := by
          unfold tentInfQQuasinorm
          simp_rw [hβ, ← ENNReal.rpow_mul]
          congr 1; field_simp [hq.ne', hq₂.ne']
        rw [heq_norm]
        exact ENNReal.rpow_lt_top_of_nonneg hpos.le hlam.ne
    · rintro ⟨α, β, hfac, hα, hβ⟩
      have hlam : lam = fun k => α k * β k := funext hfac
      rw [hlam]
      exact lt_of_le_of_lt (h3 α β) (ENNReal.mul_lt_top hα hβ)
  have h5 : ∀ α β : κ → ℂ,
      tentQuasinorm σ Γ p q (fun k => α k * β k) ≤
        tentQuasinorm σ Γ p₁ q₁ α * tentQuasinorm σ Γ p₂ q₂ β := by
    intro α β
    unfold tentQuasinorm
    let Gα : Ω → ℝ≥0∞ := fun ξ => (∑' k : κ, if k ∈ Γ ξ then ‖α k‖ₑ ^ q₁ else 0) ^ (1 / q₁)
    let Gβ : Ω → ℝ≥0∞ := fun ξ => (∑' k : κ, if k ∈ Γ ξ then ‖β k‖ₑ ^ q₂ else 0) ^ (1 / q₂)
    have hmeas_Gα : Measurable Gα :=
      (Measurable.tsum fun k =>
        Measurable.ite (hΓ k) measurable_const measurable_const).pow_const _
    have hmeas_Gβ : Measurable Gβ :=
      (Measurable.tsum fun k =>
        Measurable.ite (hΓ k) measurable_const measurable_const).pow_const _
    have hpt : ∀ ξ : Ω,
        (∑' k : κ, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (p / q) ≤
          (Gα ξ * Gβ ξ) ^ p := by
      intro ξ
      let wξ : κ → ℝ≥0∞ := fun k => if k ∈ Γ ξ then 1 else 0
      have hts : ∀ (r : ℝ) (f : κ → ℝ≥0∞),
          (∑' k : κ, if k ∈ Γ ξ then f k ^ r else 0) = ∑' k : κ, f k ^ r * wξ k :=
        fun r f => tsum_congr fun k => by simp only [wξ]; split_ifs <;> simp
      have hinner :
          (∑' k : κ, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (1 / q) ≤ Gα ξ * Gβ ξ := by
        simp_rw [enorm_mul]
        dsimp only [Gα, Gβ]
        rw [hts q (fun k => ‖α k‖ₑ * ‖β k‖ₑ), hts q₁, hts q₂]
        exact tsum_mul_rpow_le hq hq₁ hq₂ hqeq (fun k => ‖α k‖ₑ) (fun k => ‖β k‖ₑ) wξ
      have hpow := ENNReal.rpow_le_rpow hinner hp.le
      rwa [← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow
    have hGα_pow : ∀ ξ, Gα ξ ^ p₁ = (∑' k : κ, if k ∈ Γ ξ then ‖α k‖ₑ ^ q₁ else 0) ^ (p₁ / q₁) :=
      fun ξ => by dsimp only [Gα]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    have hGβ_pow : ∀ ξ, Gβ ξ ^ p₂ = (∑' k : κ, if k ∈ Γ ξ then ‖β k‖ₑ ^ q₂ else 0) ^ (p₂ / q₂) :=
      fun ξ => by dsimp only [Gβ]; rw [← ENNReal.rpow_mul, one_div_mul_eq_div]
    calc (∫⁻ ξ, (∑' k : κ, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (p / q) ∂σ) ^ (1 / p)
        ≤ (∫⁻ ξ, (Gα ξ * Gβ ξ) ^ p ∂σ) ^ (1 / p) :=
            ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
      _ ≤ (∫⁻ ξ, Gα ξ ^ p₁ ∂σ) ^ (1 / p₁) * (∫⁻ ξ, Gβ ξ ^ p₂ ∂σ) ^ (1 / p₂) :=
            lintegral_mul_rpow_le σ hp hp₁ hp₂ hpeq hmeas_Gα.aemeasurable hmeas_Gβ.aemeasurable
      _ = (∫⁻ ξ, (∑' k : κ, if k ∈ Γ ξ then ‖α k‖ₑ ^ q₁ else 0) ^ (p₁ / q₁) ∂σ) ^ (1 / p₁) *
          (∫⁻ ξ, (∑' k : κ, if k ∈ Γ ξ then ‖β k‖ₑ ^ q₂ else 0) ^ (p₂ / q₂) ∂σ) ^ (1 / p₂) := by
            simp_rw [hGα_pow, hGβ_pow]
  exact ⟨h1, h2, h3, h4, h5⟩

end Proof_arxiv_1904_00359

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00359.main :=
  Proof_arxiv_1904_00359.solution
