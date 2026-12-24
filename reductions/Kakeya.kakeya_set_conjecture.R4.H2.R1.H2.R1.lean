import OMAReductions.R_Kakeya_kakeya_set_conjecture_R4_H2_R1

/-!
# Restricted Kakeya maximal estimate: removal of the trivial volume regimes

Reduces `OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1.H2` (the restricted-type Kakeya maximal
estimate with frozen denominator `c * δ ^ (n - 1)`, in dimensions `n ≥ 3`) to its genuine
intermediate volume window `δ ^ n < |A| < δ ^ (n * η)`.

Proved unconditionally here:
* Small sets (`|A| ≤ δ ^ n`): every tube slice has mass at most `|A|`, and
  `|A| = |A| ^ (1 / n) * |A| ^ (1 - 1 / n) ≤ |A| ^ (1 / n) * δ ^ (n - 1)`, so the maximal
  function is pointwise at most `|A| ^ (1 / n) / c`.
* Large sets (`|A| ≥ δ ^ (n * η)`): every tube slice has mass at most the tube volume,
  which is at most `K * δ ^ (n - 1)` by the covering bound of the parent module, so the
  maximal function is pointwise at most `K / c`, while `δ ^ (-η) * |A| ^ (1 / n) ≥ 1`.
In both regimes the spherical integral is bounded by the required right-hand side, with
constants depending only on `n` and `c`.

The remaining window is split by dimension:
1. `H1`: the window estimate in `ℝ³`, the first dimension in which the Kakeya set conjecture is now settled.
2. `H2`: the window estimate in `ℝⁿ`, `n ≥ 4`.
-/

namespace OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1

open MeasureTheory Filter Metric
open scoped ENNReal

/-- The restricted maximal estimate in `ℝ³` on the intermediate window
`δ ^ 3 < |A| < δ ^ (3 * η)`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet A → ENNReal.ofReal (δ ^ 3) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((3 : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (3 - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (3 : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (3 : ℝ))

/-- The restricted maximal estimate in `ℝⁿ`, `n ≥ 4`, on the intermediate window
`δ ^ n < |A| < δ ^ (n * η)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ η : ℝ, 0 < η → ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
      MeasurableSet A → ENNReal.ofReal (δ ^ n) < volume A →
      volume A < ENNReal.ofReal (δ ^ ((n : ℝ) * η)) →
      (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
        ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
          ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
            (1 - 1 / (n : ℝ))

/-- The mass of an indicator on a measurable slice is the volume of the intersection. -/
theorem slice_mass {n : ℕ} (A T : Set (EuclideanSpace ℝ (Fin n))) (hA : MeasurableSet A) :
    ∫⁻ y in T, ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ = volume (A ∩ T) := by
  have hfun : (fun y => ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) = A.indicator 1 := by
    funext y
    by_cases h : y ∈ A <;> simp [h]
  rw [hfun, lintegral_indicator_one hA, Measure.restrict_apply hA]

/-- The pointwise maximal function is bounded by `b` as soon as every slice mass is. -/
theorem maximal_le {n : ℕ} {δ c b : ℝ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (hA : MeasurableSet A) (hcd : 0 < c * δ ^ (n - 1)) (ω : EuclideanSpace ℝ (Fin n))
    (hslice : ∀ x, volume (A ∩ ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ)
      ≤ ENNReal.ofReal (b * (c * δ ^ (n - 1)))) :
    (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1))) ≤
      ENNReal.ofReal b := by
  refine iSup_le fun x => ?_
  rw [slice_mass A _ hA]
  calc volume (A ∩ ⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ) /
        ENNReal.ofReal (c * δ ^ (n - 1))
      ≤ ENNReal.ofReal (b * (c * δ ^ (n - 1))) / ENNReal.ofReal (c * δ ^ (n - 1)) :=
        ENNReal.div_le_div_right (hslice x) _
    _ = ENNReal.ofReal b := by
        rw [← ENNReal.ofReal_div_of_pos hcd]
        congr 1
        exact mul_div_cancel_right₀ b hcd.ne'

/-- Integrating a pointwise bound against the sphere measure. -/
theorem integral_le {n : ℕ} {δ c b : ℝ} (A : Set (EuclideanSpace ℝ (Fin n)))
    (hbound : ∀ ω : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 →
      (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1))) ≤
      ENNReal.ofReal b) :
    (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
        ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
        ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
      ENNReal.ofReal b *
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ := by
  rw [← lintegral_const]
  exact lintegral_mono_ae ((OMA.R_Kakeya_kakeya_set_conjecture_R4.ae_sphereMeasure_norm n).mono
    fun ω hω => hbound ω hω)

/-- Real form of the right-hand side. -/
theorem rhs_eq {n : ℕ} (hn : 1 ≤ n) {C δ η a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) :
    ENNReal.ofReal (C * δ ^ (-η)) * ENNReal.ofReal a ^ (1 / (n : ℝ)) *
        ENNReal.ofReal s ^ (1 - 1 / (n : ℝ)) =
      ENNReal.ofReal (C * δ ^ (-η) * a ^ (1 / (n : ℝ)) * s ^ (1 - 1 / (n : ℝ))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hn'
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by positivity), ENNReal.ofReal_rpow_of_nonneg hs hp]
  by_cases hC : 0 ≤ C * δ ^ (-η)
  · rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
  · push Not at hC
    rw [ENNReal.ofReal_of_nonpos hC.le, zero_mul, zero_mul, eq_comm]
    apply ENNReal.ofReal_of_nonpos
    have h1 : 0 ≤ a ^ (1 / (n : ℝ)) * s ^ (1 - 1 / (n : ℝ)) := by positivity
    nlinarith

/-- `s = s ^ (1 / n) * s ^ (1 - 1 / n)` for `s ≥ 0`. -/
theorem split_rpow {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 ≤ s) :
    s = s ^ (1 / (n : ℝ)) * s ^ (1 - 1 / (n : ℝ)) := by
  rcases hs.lt_or_eq with hs | hs
  · rw [← Real.rpow_add hs]; simp
  · subst hs
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < 1 / (n : ℝ) := by positivity
    rw [Real.zero_rpow hpos.ne', zero_mul]

/-- The trivial regimes: the estimate holds on small and large sets, for every `n ≥ 1`,
with a constant depending only on `n` and `c`; together with the window estimate it holds
for all sets. -/
theorem core {n : ℕ} (hn : 1 ≤ n) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hmid : ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
        MeasurableSet A → ENNReal.ofReal (δ ^ n) < volume A →
        volume A < ENNReal.ofReal (δ ^ ((n : ℝ) * η)) →
        (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2),
          Metric.ball (x + t • ω) δ),
          ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
          ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
              (1 - 1 / (n : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ A : Set (EuclideanSpace ℝ (Fin n)),
        MeasurableSet A → volume A ≠ ∞ →
        (∫⁻ ω, (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2),
          Metric.ball (x + t • ω) δ),
          ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1)))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val)) ≤
          ENNReal.ofReal (C * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
            ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val) Set.univ ^
              (1 - 1 / (n : ℝ)) := by
  obtain ⟨C₀, hC₀, hC₀b⟩ := hmid
  set σ := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map Subtype.val with hσ
  have hσfin : σ Set.univ ≠ ∞ := measure_ne_top σ Set.univ
  set s := (σ Set.univ).toReal with hs_def
  have hs : 0 ≤ s := ENNReal.toReal_nonneg
  have hσs : σ Set.univ = ENNReal.ofReal s := (ENNReal.ofReal_toReal hσfin).symm
  set K := 2 ^ (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) with hK_def
  have hK : 0 ≤ K := by positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : 0 < 1 / (n : ℝ) := by positivity
  set S := s ^ (1 / (n : ℝ)) with hS_def
  have hS : 0 ≤ S := by positivity
  refine ⟨C₀ + S / c + K * S / c, by positivity, fun δ hδ hδ1 A hA hAfin => ?_⟩
  set a := (volume A).toReal with ha_def
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hAa : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hAfin).symm
  have hcd : 0 < c * δ ^ (n - 1) := by positivity
  have hdη : 1 ≤ δ ^ (-η) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hdη0 : 0 ≤ δ ^ (-η) := by positivity
  have hsplit := split_rpow hn hs
  -- right-hand side in real form
  have hR : ENNReal.ofReal ((C₀ + S / c + K * S / c) * δ ^ (-η)) * volume A ^ (1 / (n : ℝ)) *
      σ Set.univ ^ (1 - 1 / (n : ℝ)) = ENNReal.ofReal ((C₀ + S / c + K * S / c) * δ ^ (-η) *
        a ^ (1 / (n : ℝ)) * s ^ (1 - 1 / (n : ℝ))) := by
    rw [hAa, hσs]; exact rhs_eq hn ha hs
  have hpn : (δ ^ n) ^ (1 - 1 / (n : ℝ)) = δ ^ (n - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub hn, Nat.cast_one]
    field_simp
  by_cases hsmall : volume A ≤ ENNReal.ofReal (δ ^ n)
  · -- small sets
    have haδ : a ≤ δ ^ n := by
      rw [hAa] at hsmall; exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsmall
    have hka : a ≤ a ^ (1 / (n : ℝ)) * δ ^ (n - 1) := by
      calc a = a ^ (1 / (n : ℝ)) * a ^ (1 - 1 / (n : ℝ)) := split_rpow hn ha
        _ ≤ a ^ (1 / (n : ℝ)) * (δ ^ n) ^ (1 - 1 / (n : ℝ)) := by
          gcongr
          rw [sub_nonneg, div_le_one (by linarith)]; exact hn'
        _ = a ^ (1 / (n : ℝ)) * δ ^ (n - 1) := by rw [hpn]
    have hpt : ∀ ω : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 →
        (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
          ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1))) ≤
        ENNReal.ofReal (a ^ (1 / (n : ℝ)) / c) := by
      intro ω _
      refine maximal_le A hA hcd ω fun x => ?_
      calc volume (A ∩ _) ≤ volume A := measure_mono Set.inter_subset_left
        _ = ENNReal.ofReal a := hAa
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc a ≤ a ^ (1 / (n : ℝ)) * δ ^ (n - 1) := hka
            _ = a ^ (1 / (n : ℝ)) / c * (c * δ ^ (n - 1)) := by field_simp
    refine (integral_le A hpt).trans ?_
    rw [hR, hσs, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hA0 : 0 ≤ a ^ (1 / (n : ℝ)) := by positivity
    have hT0 : 0 ≤ s ^ (1 - 1 / (n : ℝ)) := by positivity
    calc a ^ (1 / (n : ℝ)) / c * s = (S / c) * (a ^ (1 / (n : ℝ)) * s ^ (1 - 1 / (n : ℝ))) := by
          rw [hS_def]; conv_lhs => rw [hsplit]
          ring
      _ ≤ ((C₀ + S / c + K * S / c) * δ ^ (-η)) *
            (a ^ (1 / (n : ℝ)) * s ^ (1 - 1 / (n : ℝ))) := by
          gcongr
          have h1 : S / c ≤ C₀ + S / c + K * S / c := by
            have : 0 ≤ K * S / c := by positivity
            linarith
          calc S / c ≤ C₀ + S / c + K * S / c := h1
            _ = (C₀ + S / c + K * S / c) * 1 := (mul_one _).symm
            _ ≤ _ := by gcongr
      _ = _ := by ring
  push Not at hsmall
  by_cases hlarge : ENNReal.ofReal (δ ^ ((n : ℝ) * η)) ≤ volume A
  · -- large sets
    have haδ : δ ^ ((n : ℝ) * η) ≤ a := by
      rw [hAa] at hlarge; exact (ENNReal.ofReal_le_ofReal_iff ha).mp hlarge
    have hone : 1 ≤ δ ^ (-η) * a ^ (1 / (n : ℝ)) := by
      have h1 : δ ^ η ≤ a ^ (1 / (n : ℝ)) := by
        calc δ ^ η = (δ ^ ((n : ℝ) * η)) ^ (1 / (n : ℝ)) := by
              rw [← Real.rpow_mul hδ.le]; congr 1; field_simp
          _ ≤ a ^ (1 / (n : ℝ)) := by gcongr
      calc (1 : ℝ) = δ ^ (-η) * δ ^ η := by
            rw [← Real.rpow_add hδ]; simp
        _ ≤ δ ^ (-η) * a ^ (1 / (n : ℝ)) := by gcongr
    have hpt : ∀ ω : EuclideanSpace ℝ (Fin n), ‖ω‖ = 1 →
        (⨆ x, (∫⁻ y in (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2), Metric.ball (x + t • ω) δ),
          ‖(A.indicator (fun _ ↦ (1 : ℂ))) y‖ₑ) / ENNReal.ofReal (c * δ ^ (n - 1))) ≤
        ENNReal.ofReal (K / c) := by
      intro ω hω
      refine maximal_le A hA hcd ω fun x => ?_
      have hT := OMA.R_Kakeya_kakeya_set_conjecture_R4.volume_tube_real_upper hn hδ hδ1 hω x
      have hTfin := (OMA.R_Kakeya_kakeya_set_conjecture_R4.volume_tube_lt_top δ ω x).ne
      calc volume (A ∩ _) ≤ volume (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2),
            Metric.ball (x + t • ω) δ) := measure_mono Set.inter_subset_right
        _ = ENNReal.ofReal (volume.real (⋃ t ∈ Set.Icc (- (1 / 2 : ℝ)) (1 / 2),
            Metric.ball (x + t • ω) δ)) := (ENNReal.ofReal_toReal hTfin).symm
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          refine hT.trans (le_of_eq ?_)
          rw [hK_def]; field_simp
    refine (integral_le A hpt).trans ?_
    rw [hR, hσs, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hT0 : 0 ≤ s ^ (1 - 1 / (n : ℝ)) := by positivity
    have hA0 : 0 ≤ a ^ (1 / (n : ℝ)) := by positivity
    calc K / c * s = (K * S / c) * s ^ (1 - 1 / (n : ℝ)) * 1 := by
          rw [hS_def]; conv_lhs => rw [hsplit]
          ring
      _ ≤ (K * S / c) * s ^ (1 - 1 / (n : ℝ)) * (δ ^ (-η) * a ^ (1 / (n : ℝ))) := by
          gcongr
      _ ≤ (C₀ + S / c + K * S / c) * s ^ (1 - 1 / (n : ℝ)) *
            (δ ^ (-η) * a ^ (1 / (n : ℝ))) := by
          gcongr
          have : 0 ≤ S / c := by positivity
          linarith
      _ = _ := by ring
  push Not at hlarge
  -- the intermediate window
  refine (hC₀b δ hδ hδ1 A hA hsmall hlarge).trans ?_
  gcongr
  have : 0 ≤ S / c + K * S / c := by positivity
  linarith

theorem main : H1 → H2 → OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1.H2 := by
  intro h1 h2 n hn η hη c hc
  rcases (show n = 3 ∨ 4 ≤ n by omega) with rfl | h4
  · exact core (by norm_num) hη hc (h1 η hη c hc)
  · exact core (by omega) hη hc (h2 n h4 η hη c hc)

end OMA.R_Kakeya_kakeya_set_conjecture_R4_H2_R1_H2_R1
