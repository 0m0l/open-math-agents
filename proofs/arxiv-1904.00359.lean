import OMAStatements.S_arxiv_1904_00359

namespace OMA_arxiv_1904_00359

open MeasureTheory
open scoped ENNReal
open scoped Classical
open OMA.S_arxiv_1904_00359

lemma holderConj_of_inv_add {r r₁ r₂ : ℝ} (hr : 0 < r) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (heq : 1 / r₁ + 1 / r₂ = 1 / r) : (r₁ / r).HolderConjugate (r₂ / r) := by
  have h1 : (r₁ / r)⁻¹ + (r₂ / r)⁻¹ = 1 := by
    have : r / r₁ + r / r₂ = 1 := by
      calc r / r₁ + r / r₂ = r * (1 / r₁ + 1 / r₂) := by ring
        _ = r * (1 / r) := by rw [heq]
        _ = 1 := by field_simp [hr.ne']
    simpa [inv_div] using this
  have hlt1 : 1 < r₁ / r := by
    have : 0 < r / r₂ := div_pos hr hr₂
    have hsum : r / r₁ + r / r₂ = 1 := by
      simpa [inv_div] using h1
    have hlt : r / r₁ < 1 := by linarith
    exact (one_lt_div hr).2 (by
      have := (div_lt_one hr₁).1 hlt
      exact this)
  rw [Real.holderConjugate_iff]
  exact ⟨hlt1, by simpa [one_div] using h1⟩

lemma iSup_rpow_eq {κ : Type} (a : κ → ℝ≥0∞) {s : ℝ} (hs : 0 < s) :
    (⨆ k, a k) ^ s = ⨆ k, a k ^ s := by
  refine le_antisymm ?_ (iSup_le fun k => ENNReal.rpow_le_rpow (le_iSup a k) hs.le)
  have hle : (⨆ k, a k) ≤ (⨆ k, a k ^ s) ^ s⁻¹ := by
    refine iSup_le fun k => ?_
    calc a k = (a k ^ s) ^ s⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs.ne', ENNReal.rpow_one]
      _ ≤ (⨆ j, a j ^ s) ^ s⁻¹ :=
          ENNReal.rpow_le_rpow (le_iSup (fun j => a j ^ s) k) (inv_nonneg.mpr hs.le)
  calc (⨆ k, a k) ^ s ≤ ((⨆ k, a k ^ s) ^ s⁻¹) ^ s := ENNReal.rpow_le_rpow hle hs.le
    _ = ⨆ k, a k ^ s := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hs.ne', ENNReal.rpow_one]

lemma tsum_mul_le_Lp_mul_Lq {κ : Type} [Countable κ] (f g : κ → ℝ≥0∞)
    {P Q : ℝ} (hPQ : P.HolderConjugate Q) :
    ∑' k, f k * g k ≤ (∑' k, f k ^ P) ^ (1 / P) * (∑' k, g k ^ Q) ^ (1 / Q) := by
  let _ : MeasurableSpace κ := ⊤
  have _ : DiscreteMeasurableSpace κ := ⟨fun _ => trivial⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count : Measure κ) hPQ
    (measurable_of_countable f).aemeasurable (measurable_of_countable g).aemeasurable
  simpa only [lintegral_count, Pi.mul_apply] using h

lemma polar_split {κ : Type} (lam : κ → ℂ) {r r₁ r₂ : ℝ}
    (hr : 0 < r) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (heq : 1 / r₁ + 1 / r₂ = 1 / r) :
    ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
      (∀ k, ‖α k‖ₑ = ‖lam k‖ₑ ^ (r / r₁)) ∧
      (∀ k, ‖β k‖ₑ = ‖lam k‖ₑ ^ (r / r₂)) := by
  set a : ℝ := r / r₁
  set b : ℝ := r / r₂
  have ha : 0 < a := div_pos hr hr₁
  have hb : 0 < b := div_pos hr hr₂
  have hab : a + b = 1 := by
    change r / r₁ + r / r₂ = 1
    calc r / r₁ + r / r₂ = r * (1 / r₁ + 1 / r₂) := by ring
      _ = r * (1 / r) := by rw [heq]
      _ = 1 := by field_simp [hr.ne']
  let α : κ → ℂ := fun k => ((‖lam k‖ ^ a : ℝ) : ℂ)
  let β : κ → ℂ := fun k => if lam k = 0 then 0 else lam k / α k
  have hα_enorm : ∀ k, ‖α k‖ₑ = ‖lam k‖ₑ ^ a := by
    intro k
    dsimp [α]
    have hnn : 0 ≤ ‖lam k‖ ^ a := Real.rpow_nonneg (norm_nonneg _) a
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hnn,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ha.le, ofReal_norm]
  refine ⟨α, β, ?_, hα_enorm, ?_⟩
  · intro k
    dsimp [β]
    by_cases hk : lam k = 0
    · simp [hk]
    · rw [if_neg hk]
      have hαne : α k ≠ 0 := by
        dsimp [α]
        exact_mod_cast (Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) a).ne'
      field_simp [hαne]
  · intro k
    dsimp [β]
    by_cases hk : lam k = 0
    · simp [hk, ENNReal.zero_rpow_of_pos hb]
    · rw [if_neg hk]
      have hαpos : 0 < ‖α k‖ := by
        dsimp [α]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) a)]
        exact Real.rpow_pos_of_pos (norm_pos_iff.mpr hk) a
      have hdiv : ‖lam k / α k‖ₑ = ‖lam k‖ₑ / ‖α k‖ₑ := by
        rw [← ofReal_norm, norm_div, ENNReal.ofReal_div_of_pos hαpos,
          ofReal_norm, ofReal_norm]
      rw [hdiv, hα_enorm k]
      have hne0 : ‖lam k‖ₑ ≠ 0 := enorm_ne_zero.mpr hk
      have hnetop : ‖lam k‖ₑ ≠ ⊤ := enorm_ne_top
      have hane0 : ‖lam k‖ₑ ^ a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hne0) hnetop).ne'
      have hanetop : ‖lam k‖ₑ ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le hnetop
      have hmul : ‖lam k‖ₑ = ‖lam k‖ₑ ^ a * ‖lam k‖ₑ ^ b := by
        rw [← ENNReal.rpow_add a b hne0 hnetop, hab, ENNReal.rpow_one]
      calc ‖lam k‖ₑ / ‖lam k‖ₑ ^ a
          = (‖lam k‖ₑ ^ a * ‖lam k‖ₑ ^ b) / ‖lam k‖ₑ ^ a := by rw [← hmul]
        _ = ‖lam k‖ₑ ^ b := by
            rw [div_eq_mul_inv, mul_comm (‖lam k‖ₑ ^ a), mul_assoc,
              ENNReal.mul_inv_cancel hane0 hanetop, mul_one]

lemma rpow_lt_top_of_rpow_lt_top {x : ℝ≥0∞} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hx : x ^ (1 / r) < ⊤) : x ^ (1 / s) < ⊤ := by
  have hxne : x ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (div_pos one_pos hr)] at hx
    exact lt_irrefl ⊤ hx
  exact ENNReal.rpow_lt_top_of_nonneg (div_pos one_pos hs).le hxne

end OMA_arxiv_1904_00359

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00359.main := by
  open OMA_arxiv_1904_00359 OMA.S_arxiv_1904_00359 MeasureTheory in
  open scoped ENNReal Classical in
  intro Ω κ ι _ _ σ Γ hΓ T w σB hσB p p₁ p₂ q q₁ q₂ hp hp₁ hp₂ hq hq₁ hq₂ hpeq hqeq
  have hP : (p₁ / p).HolderConjugate (p₂ / p) := holderConj_of_inv_add hp hp₁ hp₂ hpeq
  have hQ : (q₁ / q).HolderConjugate (q₂ / q) := holderConj_of_inv_add hq hq₁ hq₂ hqeq
  -- Part 1: T^p_∞ Holder
  have part1 : ∀ α β : κ → ℂ,
      tentPInfQuasinorm σ Γ p (fun k => α k * β k) ≤
        tentPInfQuasinorm σ Γ p₁ α * tentPInfQuasinorm σ Γ p₂ β := by
    intro α β
    unfold tentPInfQuasinorm
    let f : Ω → ℝ≥0∞ := fun ξ => ⨆ k, if k ∈ Γ ξ then ‖α k‖ₑ else 0
    let g : Ω → ℝ≥0∞ := fun ξ => ⨆ k, if k ∈ Γ ξ then ‖β k‖ₑ else 0
    let h : Ω → ℝ≥0∞ := fun ξ => ⨆ k, if k ∈ Γ ξ then ‖α k * β k‖ₑ else 0
    have hf_meas : Measurable f :=
      Measurable.iSup fun k => Measurable.ite (hΓ k) measurable_const measurable_const
    have hg_meas : Measurable g :=
      Measurable.iSup fun k => Measurable.ite (hΓ k) measurable_const measurable_const
    have hpt : ∀ ξ, h ξ ^ p ≤ f ξ ^ p * g ξ ^ p := by
      intro ξ
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le]
      refine ENNReal.rpow_le_rpow ?_ hp.le
      refine iSup_le fun k => ?_
      by_cases hk : k ∈ Γ ξ
      · simp only [if_pos hk, enorm_mul]
        exact mul_le_mul'
          (le_iSup_of_le k (by simp [hk]))
          (le_iSup_of_le k (by simp [hk]))
      · simp [hk]
    have hint : ∫⁻ ξ, h ξ ^ p ∂σ ≤
        (∫⁻ ξ, f ξ ^ p₁ ∂σ) ^ (p / p₁) * (∫⁻ ξ, g ξ ^ p₂ ∂σ) ^ (p / p₂) := by
      calc ∫⁻ ξ, h ξ ^ p ∂σ
          ≤ ∫⁻ ξ, f ξ ^ p * g ξ ^ p ∂σ := lintegral_mono hpt
        _ ≤ (∫⁻ ξ, (f ξ ^ p) ^ (p₁ / p) ∂σ) ^ (1 / (p₁ / p)) *
              (∫⁻ ξ, (g ξ ^ p) ^ (p₂ / p) ∂σ) ^ (1 / (p₂ / p)) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq σ hP
              (hf_meas.pow_const p).aemeasurable (hg_meas.pow_const p).aemeasurable
        _ = (∫⁻ ξ, f ξ ^ p₁ ∂σ) ^ (p / p₁) * (∫⁻ ξ, g ξ ^ p₂ ∂σ) ^ (p / p₂) := by
            have hf' : (fun ξ => (f ξ ^ p) ^ (p₁ / p)) = fun ξ => f ξ ^ p₁ := by
              ext ξ; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
            have hg' : (fun ξ => (g ξ ^ p) ^ (p₂ / p)) = fun ξ => g ξ ^ p₂ := by
              ext ξ; rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp.ne']
            rw [hf', hg', one_div_div, one_div_div]
    calc (∫⁻ ξ, h ξ ^ p ∂σ) ^ (1 / p)
        ≤ ((∫⁻ ξ, f ξ ^ p₁ ∂σ) ^ (p / p₁) * (∫⁻ ξ, g ξ ^ p₂ ∂σ) ^ (p / p₂)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint (div_pos one_pos hp).le
      _ = (∫⁻ ξ, f ξ ^ p₁ ∂σ) ^ (1 / p₁) * (∫⁻ ξ, g ξ ^ p₂ ∂σ) ^ (1 / p₂) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos one_pos hp).le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [hp.ne', hp₁.ne', hp₂.ne']
  -- Part 2: T^p_∞ exact factorization
  have part2 : ∀ lam : κ → ℂ,
      tentPInfQuasinorm σ Γ p lam < ⊤ ↔
        ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
          tentPInfQuasinorm σ Γ p₁ α < ⊤ ∧ tentPInfQuasinorm σ Γ p₂ β < ⊤ := by
    intro lam
    constructor
    · intro hlam
      obtain ⟨α, β, heq, hα, hβ⟩ := polar_split lam hp hp₁ hp₂ hpeq
      have hα_int : (∫⁻ ξ, (⨆ k, if k ∈ Γ ξ then ‖α k‖ₑ else 0) ^ p₁ ∂σ) =
          ∫⁻ ξ, (⨆ k, if k ∈ Γ ξ then ‖lam k‖ₑ else 0) ^ p ∂σ := by
        refine lintegral_congr fun ξ => ?_
        rw [iSup_rpow_eq _ hp₁, iSup_rpow_eq _ hp]
        refine iSup_congr fun k => ?_
        by_cases hk : k ∈ Γ ξ
        · simp only [if_pos hk, hα k, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp₁.ne']
        · simp [hk, ENNReal.zero_rpow_of_pos hp₁, ENNReal.zero_rpow_of_pos hp]
      have hβ_int : (∫⁻ ξ, (⨆ k, if k ∈ Γ ξ then ‖β k‖ₑ else 0) ^ p₂ ∂σ) =
          ∫⁻ ξ, (⨆ k, if k ∈ Γ ξ then ‖lam k‖ₑ else 0) ^ p ∂σ := by
        refine lintegral_congr fun ξ => ?_
        rw [iSup_rpow_eq _ hp₂, iSup_rpow_eq _ hp]
        refine iSup_congr fun k => ?_
        by_cases hk : k ∈ Γ ξ
        · simp only [if_pos hk, hβ k, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp₂.ne']
        · simp [hk, ENNReal.zero_rpow_of_pos hp₂, ENNReal.zero_rpow_of_pos hp]
      refine ⟨α, β, heq, ?_, ?_⟩
      · unfold tentPInfQuasinorm at hlam ⊢
        rw [hα_int]
        exact rpow_lt_top_of_rpow_lt_top hp hp₁ hlam
      · unfold tentPInfQuasinorm at hlam ⊢
        rw [hβ_int]
        exact rpow_lt_top_of_rpow_lt_top hp hp₂ hlam
    · rintro ⟨α, β, heq, hα, hβ⟩
      have hlam_eq : lam = fun k => α k * β k := funext heq
      rw [hlam_eq]
      exact lt_of_le_of_lt (part1 α β) (ENNReal.mul_lt_top hα hβ)
  -- Part 3: T^∞_q Holder
  have part3 : ∀ α β : κ → ℂ,
      tentInfQQuasinorm T w σB q (fun k => α k * β k) ≤
        tentInfQQuasinorm T w σB q₁ α * tentInfQQuasinorm T w σB q₂ β := by
    intro α β
    unfold tentInfQQuasinorm
    have hqsum : q / q₁ + q / q₂ = 1 := by
      calc q / q₁ + q / q₂ = q * (1 / q₁ + 1 / q₂) := by ring
        _ = q * (1 / q) := by rw [hqeq]
        _ = 1 := by field_simp [hq.ne']
    have hqa : 0 < q / q₁ := div_pos hq hq₁
    have hqb : 0 < q / q₂ := div_pos hq hq₂
    let A : ι → ℝ≥0∞ := fun i => (∑' k, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) / σB i
    let B : ι → ℝ≥0∞ := fun i => (∑' k, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) / σB i
    have hsup : (⨆ i, (∑' k, if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0) / σB i) ≤
        (⨆ i, A i) ^ (q / q₁) * (⨆ i, B i) ^ (q / q₂) := by
      refine iSup_le fun i => ?_
      let f : κ → ℝ≥0∞ := fun k => if k ∈ T i then ‖α k‖ₑ ^ q * w k ^ (q / q₁) else 0
      let g : κ → ℝ≥0∞ := fun k => if k ∈ T i then ‖β k‖ₑ ^ q * w k ^ (q / q₂) else 0
      have hterm : ∀ k, (if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0) = f k * g k := by
        intro k
        dsimp [f, g]
        by_cases hk : k ∈ T i
        · simp only [if_pos hk, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
          have hw : w k = w k ^ (q / q₁) * w k ^ (q / q₂) := by
            rw [← ENNReal.rpow_add_of_nonneg (q / q₁) (q / q₂) hqa.le hqb.le, hqsum, ENNReal.rpow_one]
          conv_lhs => rw [hw]
          ring
        · simp [hk]
      have hfpow : ∀ k, f k ^ (q₁ / q) = if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0 := by
        intro k
        dsimp [f]
        by_cases hk : k ∈ T i
        · simp only [if_pos hk, ENNReal.mul_rpow_of_nonneg _ _ (div_pos hq₁ hq).le,
            ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne']
          have h1 : q / q₁ * (q₁ / q) = 1 := by field_simp [hq.ne', hq₁.ne']
          rw [h1, ENNReal.rpow_one]
        · simp [hk, ENNReal.zero_rpow_of_pos (div_pos hq₁ hq)]
      have hgpow : ∀ k, g k ^ (q₂ / q) = if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0 := by
        intro k
        dsimp [g]
        by_cases hk : k ∈ T i
        · simp only [if_pos hk, ENNReal.mul_rpow_of_nonneg _ _ (div_pos hq₂ hq).le,
            ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne']
          have h1 : q / q₂ * (q₂ / q) = 1 := by field_simp [hq.ne', hq₂.ne']
          rw [h1, ENNReal.rpow_one]
        · simp [hk, ENNReal.zero_rpow_of_pos (div_pos hq₂ hq)]
      have htsum : (∑' k, if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0) ≤
          (∑' k, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) ^ (q / q₁) *
          (∑' k, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) ^ (q / q₂) := by
        calc (∑' k, if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0)
            = ∑' k, f k * g k := tsum_congr hterm
          _ ≤ (∑' k, f k ^ (q₁ / q)) ^ (1 / (q₁ / q)) *
                (∑' k, g k ^ (q₂ / q)) ^ (1 / (q₂ / q)) := tsum_mul_le_Lp_mul_Lq f g hQ
          _ = (∑' k, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) ^ (q / q₁) *
                (∑' k, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) ^ (q / q₂) := by
              simp only [hfpow, hgpow, one_div_div]
      have hdiv : ∀ (x y : ℝ≥0∞), (x ^ (q / q₁) * y ^ (q / q₂)) / σB i =
          (x / σB i) ^ (q / q₁) * (y / σB i) ^ (q / q₂) := by
        intro x y
        simp only [ENNReal.div_eq_inv_mul,
          ENNReal.mul_rpow_of_nonneg _ _ hqa.le, ENNReal.mul_rpow_of_nonneg _ _ hqb.le]
        have hinv : (σB i)⁻¹ = (σB i)⁻¹ ^ (q / q₁) * (σB i)⁻¹ ^ (q / q₂) := by
          rw [← ENNReal.rpow_add_of_nonneg (q / q₁) (q / q₂) hqa.le hqb.le, hqsum, ENNReal.rpow_one]
        conv_lhs => rw [hinv]
        ring
      calc (∑' k, if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0) / σB i
          ≤ ((∑' k, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) ^ (q / q₁) *
              (∑' k, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) ^ (q / q₂)) / σB i :=
            ENNReal.div_le_div_right htsum (σB i)
        _ = (A i) ^ (q / q₁) * (B i) ^ (q / q₂) := hdiv _ _
        _ ≤ (⨆ j, A j) ^ (q / q₁) * (⨆ j, B j) ^ (q / q₂) :=
            mul_le_mul' (ENNReal.rpow_le_rpow (le_iSup A i) hqa.le)
              (ENNReal.rpow_le_rpow (le_iSup B i) hqb.le)
    calc (⨆ i, (∑' k, if k ∈ T i then ‖α k * β k‖ₑ ^ q * w k else 0) / σB i) ^ (1 / q)
        ≤ ((⨆ i, A i) ^ (q / q₁) * (⨆ i, B i) ^ (q / q₂)) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hsup (div_pos one_pos hq).le
      _ = (⨆ i, A i) ^ (1 / q₁) * (⨆ i, B i) ^ (1 / q₂) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos one_pos hq).le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [hq.ne', hq₁.ne', hq₂.ne']
  -- Part 4: T^∞_q exact factorization
  have part4 : ∀ lam : κ → ℂ,
      tentInfQQuasinorm T w σB q lam < ⊤ ↔
        ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧
          tentInfQQuasinorm T w σB q₁ α < ⊤ ∧ tentInfQQuasinorm T w σB q₂ β < ⊤ := by
    intro lam
    constructor
    · intro hlam
      obtain ⟨α, β, heq, hα, hβ⟩ := polar_split lam hq hq₁ hq₂ hqeq
      have hα_sup : (⨆ i, (∑' k, if k ∈ T i then ‖α k‖ₑ ^ q₁ * w k else 0) / σB i) =
          ⨆ i, (∑' k, if k ∈ T i then ‖lam k‖ₑ ^ q * w k else 0) / σB i := by
        refine iSup_congr fun i => ?_
        congr 1
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ T i
        · simp only [if_pos hk, hα k, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hq₁.ne']
        · simp [hk]
      have hβ_sup : (⨆ i, (∑' k, if k ∈ T i then ‖β k‖ₑ ^ q₂ * w k else 0) / σB i) =
          ⨆ i, (∑' k, if k ∈ T i then ‖lam k‖ₑ ^ q * w k else 0) / σB i := by
        refine iSup_congr fun i => ?_
        congr 1
        refine tsum_congr fun k => ?_
        by_cases hk : k ∈ T i
        · simp only [if_pos hk, hβ k, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hq₂.ne']
        · simp [hk]
      refine ⟨α, β, heq, ?_, ?_⟩
      · unfold tentInfQQuasinorm at hlam ⊢
        rw [hα_sup]
        exact rpow_lt_top_of_rpow_lt_top hq hq₁ hlam
      · unfold tentInfQQuasinorm at hlam ⊢
        rw [hβ_sup]
        exact rpow_lt_top_of_rpow_lt_top hq hq₂ hlam
    · rintro ⟨α, β, heq, hα, hβ⟩
      have hlam_eq : lam = fun k => α k * β k := funext heq
      rw [hlam_eq]
      exact lt_of_le_of_lt (part3 α β) (ENNReal.mul_lt_top hα hβ)
  -- Part 5: T^p_q Holder
  have part5 : ∀ α β : κ → ℂ,
      tentQuasinorm σ Γ p q (fun k => α k * β k) ≤
        tentQuasinorm σ Γ p₁ q₁ α * tentQuasinorm σ Γ p₂ q₂ β := by
    intro α β
    unfold tentQuasinorm
    let F : Ω → ℝ≥0∞ := fun ξ => ∑' k, if k ∈ Γ ξ then ‖α k‖ₑ ^ q₁ else 0
    let G : Ω → ℝ≥0∞ := fun ξ => ∑' k, if k ∈ Γ ξ then ‖β k‖ₑ ^ q₂ else 0
    have hF_meas : Measurable F :=
      Measurable.tsum fun k => Measurable.ite (hΓ k) measurable_const measurable_const
    have hG_meas : Measurable G :=
      Measurable.tsum fun k => Measurable.ite (hΓ k) measurable_const measurable_const
    have hpt : ∀ ξ, (∑' k, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (p / q) ≤
        F ξ ^ (p / q₁) * G ξ ^ (p / q₂) := by
      intro ξ
      let f : κ → ℝ≥0∞ := fun k => if k ∈ Γ ξ then ‖α k‖ₑ ^ q else 0
      let g : κ → ℝ≥0∞ := fun k => if k ∈ Γ ξ then ‖β k‖ₑ ^ q else 0
      have hterm : ∀ k, (if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) = f k * g k := by
        intro k
        dsimp [f, g]
        by_cases hk : k ∈ Γ ξ
        · simp [hk, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hq.le]
        · simp [hk]
      have hfpow : ∀ k, f k ^ (q₁ / q) = if k ∈ Γ ξ then ‖α k‖ₑ ^ q₁ else 0 := by
        intro k
        dsimp [f]
        by_cases hk : k ∈ Γ ξ
        · simp only [if_pos hk, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne']
        · simp [hk, ENNReal.zero_rpow_of_pos (div_pos hq₁ hq)]
      have hgpow : ∀ k, g k ^ (q₂ / q) = if k ∈ Γ ξ then ‖β k‖ₑ ^ q₂ else 0 := by
        intro k
        dsimp [g]
        by_cases hk : k ∈ Γ ξ
        · simp only [if_pos hk, ← ENNReal.rpow_mul, mul_div_cancel₀ _ hq.ne']
        · simp [hk, ENNReal.zero_rpow_of_pos (div_pos hq₂ hq)]
      have htsum : (∑' k, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ≤
          F ξ ^ (q / q₁) * G ξ ^ (q / q₂) := by
        calc (∑' k, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0)
            = ∑' k, f k * g k := tsum_congr hterm
          _ ≤ (∑' k, f k ^ (q₁ / q)) ^ (1 / (q₁ / q)) *
                (∑' k, g k ^ (q₂ / q)) ^ (1 / (q₂ / q)) := tsum_mul_le_Lp_mul_Lq f g hQ
          _ = F ξ ^ (q / q₁) * G ξ ^ (q / q₂) := by
              simp only [hfpow, hgpow, one_div_div, F, G]
      calc (∑' k, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (p / q)
          ≤ (F ξ ^ (q / q₁) * G ξ ^ (q / q₂)) ^ (p / q) :=
            ENNReal.rpow_le_rpow htsum (div_pos hp hq).le
        _ = F ξ ^ (p / q₁) * G ξ ^ (p / q₂) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp hq).le,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            congr 2 <;> field_simp [hq.ne', hq₁.ne', hq₂.ne']
    have hint : ∫⁻ ξ, (∑' k, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (p / q) ∂σ ≤
        (∫⁻ ξ, F ξ ^ (p₁ / q₁) ∂σ) ^ (p / p₁) * (∫⁻ ξ, G ξ ^ (p₂ / q₂) ∂σ) ^ (p / p₂) := by
      calc ∫⁻ ξ, (∑' k, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (p / q) ∂σ
          ≤ ∫⁻ ξ, F ξ ^ (p / q₁) * G ξ ^ (p / q₂) ∂σ := lintegral_mono hpt
        _ ≤ (∫⁻ ξ, (F ξ ^ (p / q₁)) ^ (p₁ / p) ∂σ) ^ (1 / (p₁ / p)) *
              (∫⁻ ξ, (G ξ ^ (p / q₂)) ^ (p₂ / p) ∂σ) ^ (1 / (p₂ / p)) :=
            ENNReal.lintegral_mul_le_Lp_mul_Lq σ hP
              (hF_meas.pow_const (p / q₁)).aemeasurable
              (hG_meas.pow_const (p / q₂)).aemeasurable
        _ = (∫⁻ ξ, F ξ ^ (p₁ / q₁) ∂σ) ^ (p / p₁) * (∫⁻ ξ, G ξ ^ (p₂ / q₂) ∂σ) ^ (p / p₂) := by
            have hF' : (fun ξ => (F ξ ^ (p / q₁)) ^ (p₁ / p)) = fun ξ => F ξ ^ (p₁ / q₁) := by
              ext ξ; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp.ne', hq₁.ne']
            have hG' : (fun ξ => (G ξ ^ (p / q₂)) ^ (p₂ / p)) = fun ξ => G ξ ^ (p₂ / q₂) := by
              ext ξ; rw [← ENNReal.rpow_mul]; congr 1; field_simp [hp.ne', hq₂.ne']
            rw [hF', hG', one_div_div, one_div_div]
    calc (∫⁻ ξ, (∑' k, if k ∈ Γ ξ then ‖α k * β k‖ₑ ^ q else 0) ^ (p / q) ∂σ) ^ (1 / p)
        ≤ ((∫⁻ ξ, F ξ ^ (p₁ / q₁) ∂σ) ^ (p / p₁) *
            (∫⁻ ξ, G ξ ^ (p₂ / q₂) ∂σ) ^ (p / p₂)) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hint (div_pos one_pos hp).le
      _ = (∫⁻ ξ, F ξ ^ (p₁ / q₁) ∂σ) ^ (1 / p₁) * (∫⁻ ξ, G ξ ^ (p₂ / q₂) ∂σ) ^ (1 / p₂) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos one_pos hp).le,
            ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          congr 2 <;> field_simp [hp.ne', hp₁.ne', hp₂.ne']
  exact ⟨part1, part2, part3, part4, part5⟩
