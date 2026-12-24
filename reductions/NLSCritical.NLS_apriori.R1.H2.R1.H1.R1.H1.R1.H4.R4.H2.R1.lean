import OMAReductions.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4

/-!
Reduction `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H2.R1` of `NLSCritical.NLS_apriori.R1.H2.R1.H1.R1.H1.R1.H4.R4.H2` (flattened 4-child Wave-2 reduction).
Credit: @ssydyc2

- `H1`: Short-time perturbation stability in `B8`.
- `H2`: Global `u0` kinetic/`B8` bounds, free-wave `B8` interpolation, and energy conservation.
- `H3`: 3D Sobolev `Ḣ^1 ↪ L^6`, Besov `B^{1/2}_{4,8} ↪ L^{12}`, and Poincare-Besov embeddings.
- `H4`: Asymptotically orthogonal nonlinear profile assembly into an approximate NLS solution.
- `main`: combines `H1, H2, H3` into long-time perturbation stability, then applies `H4`.
-/

namespace OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1

open MeasureTheory Set Filter Real FourierTransform NLSCritical Complex Function EuclideanSpace
open scoped Laplacian ContDiff ENNReal

private lemma integral_le_lintegral_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  by_cases hi : Integrable f μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf),
      ENNReal.toReal_ofReal (integral_nonneg hf)]
  · rw [integral_undef hi]
    exact ENNReal.toReal_nonneg

private lemma lintegral_Icc_split {G : ℝ → ℝ≥0∞} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ t in Icc a c, G t = (∫⁻ t in Icc a b, G t) + ∫⁻ t in Icc b c, G t := by
  have hun : Icc a c = Icc a b ∪ Ioc b c := (Icc_union_Ioc_eq_Icc hab hbc).symm
  have hdisj : Disjoint (Icc a b) (Ioc b c) := Set.disjoint_left.mpr fun t ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
  rw [hun, lintegral_union measurableSet_Ioc hdisj, Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma lintegral_Icc_self_zero (G : ℝ → ℝ≥0∞) (a : ℝ) :
    ∫⁻ t in Icc a a, G t = 0 := by
  rw [Set.Icc_self, Measure.restrict_eq_zero.mpr (by simp [Real.volume_singleton]), lintegral_zero_measure]

private lemma continuousOn_lintegral_toReal {G : ℝ → ℝ≥0∞} (hG : Measurable G) {a b : ℝ}
    (hab : a ≤ b) (hfin : ∫⁻ t in Icc a b, G t ≠ ⊤) :
    ContinuousOn (fun t => (∫⁻ r in Icc a t, G r).toReal) (Icc a b) := by
  let f : ℝ → ℝ := (Icc a b).indicator (fun r => (G r).toReal)
  have hf_int : Integrable f volume := by
    refine ⟨(hG.ennreal_toReal.indicator measurableSet_Icc).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun r => by
      dsimp only [f]; by_cases h : r ∈ Icc a b <;> simp [h, ENNReal.toReal_nonneg])]
    have hle : ∫⁻ r, ENNReal.ofReal (f r) ≤ ∫⁻ r in Icc a b, G r := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_mono fun r => ?_
      dsimp only [f]
      by_cases h : r ∈ Icc a b
      · simp [h, ENNReal.ofReal_toReal_le]
      · simp [h]
    exact lt_of_le_of_lt hle (lt_top_iff_ne_top.mpr hfin)
  have hcont : Continuous (fun t => ∫ r in a..t, f r) :=
    intervalIntegral.continuous_primitive (fun x y => hf_int.intervalIntegrable) a
  have hae_lt : ∀ᵐ r ∂(volume.restrict (Icc a b)), G r ≠ ⊤ :=
    ae_lt_top hG hfin |>.mono fun _ hr => hr.ne
  refine hcont.continuousOn.congr fun t ht => ?_
  dsimp only; symm
  rw [intervalIntegral.integral_of_le ht.1]
  have hsub : Ioc a t ⊆ Icc a b := fun r hr => ⟨hr.1.le, hr.2.trans ht.2⟩
  have h1 : ∫ r in Ioc a t, f r = ∫ r in Ioc a t, (G r).toReal :=
    setIntegral_congr_fun measurableSet_Ioc fun r hr => Set.indicator_of_mem (hsub hr) _
  rw [h1]
  have hf_sub : IntegrableOn (fun r => (G r).toReal) (Ioc a t) volume :=
    (hf_int.integrableOn.mono_set hsub).congr_fun (fun r hr => Set.indicator_of_mem (hsub hr) _) measurableSet_Ioc
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hf_sub.aestronglyMeasurable]
  congr 1
  rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  refine lintegral_congr_ae ?_
  have hae_sub : ∀ᵐ r ∂(volume.restrict (Ioc a t)), G r ≠ ⊤ :=
    ae_restrict_of_ae_restrict_of_subset hsub hae_lt
  exact hae_sub.mono fun r hr => ENNReal.ofReal_toReal hr

private lemma chop_Icc_lintegral_aux {G : ℝ → ℝ≥0∞} (hG : Measurable G) {η : ℝ} (hη : 0 < η) :
    ∀ (n : ℕ) (a b : ℝ), a ≤ b →
      ∫⁻ r in Icc a b, G r ≤ ENNReal.ofReal (((n + 1 : ℕ) : ℝ) * η) →
      ∃ t : Fin (n + 2) → ℝ,
        t 0 = a ∧ t ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ = b ∧
        (∀ k : Fin (n + 1), t k.castSucc ≤ t k.succ) ∧
        (∀ k : Fin (n + 1), ∫⁻ r in Icc (t k.castSucc) (t k.succ), G r ≤ ENNReal.ofReal η) := by
  intro n
  induction n with
  | zero =>
    intro a b hab hle
    refine ⟨Fin.cons a (fun _ => b), rfl, rfl, fun k => ?_, fun k => ?_⟩
    · fin_cases k; exact hab
    · fin_cases k
      simpa using hle
  | succ m ih =>
    intro a b hab hle
    by_cases hsmall : ∫⁻ r in Icc a b, G r ≤ ENNReal.ofReal η
    · refine ⟨Fin.cons a (fun _ => b), rfl, rfl, fun k => ?_, fun k => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) k
        · exact hab
        · exact le_rfl
      · refine Fin.cases ?_ (fun j => ?_) k
        · exact hsmall
        · simp [lintegral_Icc_self_zero]
    · push_neg at hsmall
      have hfin : ∫⁻ r in Icc a b, G r ≠ ⊤ :=
        (lt_of_le_of_lt hle ENNReal.ofReal_lt_top).ne
      let F : ℝ → ℝ := fun t => (∫⁻ r in Icc a t, G r).toReal
      have hF_cont : ContinuousOn F (Icc a b) := continuousOn_lintegral_toReal hG hab hfin
      have hFa : F a = 0 := by simp [F, lintegral_Icc_self_zero]
      have hFb : η < F b := by
        have hlt := ENNReal.toReal_strict_mono hfin hsmall
        rwa [ENNReal.toReal_ofReal hη.le] at hlt
      have hmem : η ∈ Icc (F a) (F b) := ⟨by linarith, hFb.le⟩
      obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc hab hF_cont hmem
      have hac_fin : ∫⁻ r in Icc a c, G r ≠ ⊤ :=
        (lt_of_le_of_lt (lintegral_mono_set (Icc_subset_Icc_right hc.2)) (lt_top_iff_ne_top.mpr hfin)).ne
      have hac_eq : ∫⁻ r in Icc a c, G r = ENNReal.ofReal η := by
        rw [← hFc, ENNReal.ofReal_toReal hac_fin]
      have hcb_le : ∫⁻ r in Icc c b, G r ≤ ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
        have hsp := lintegral_Icc_split (G := G) hc.1 hc.2
        rw [hac_eq] at hsp
        have hsum : ENNReal.ofReal η + ∫⁻ r in Icc c b, G r ≤
            ENNReal.ofReal η + ENNReal.ofReal (((m + 1 : ℕ) : ℝ) * η) := by
          rw [← hsp, ← ENNReal.ofReal_add hη.le (by positivity)]
          refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
          push_cast; ring_nf; exact le_rfl
        exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum
      obtain ⟨t', ht'0, ht'last, ht'mono, ht'int⟩ := ih c b hc.2 hcb_le
      refine ⟨Fin.cons a t', rfl, ht'last, fun k => ?_, fun k => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) k
        · simpa [ht'0] using hc.1
        · simpa using ht'mono j
      · refine Fin.cases ?_ (fun j => ?_) k
        · simpa [ht'0, hac_eq]
        · simpa using ht'int j


/-- Short-time perturbation stability in `B8` assuming the 3D Besov and Sobolev embeddings. -/
def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ; let ofR := ENNReal.ofReal
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let Sc (u : ℝ → R3 → ℂ) := ContDiff ℝ ∞ (uncurry u) ∧ (∀ t, ∃ h : S, u t = h) ∧ (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u t) y = w t y)
  let kin (f : R3 → ℂ) := (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ f y (single j 1)‖ ^ 2
  let Res (u : ℝ → R3 → ℂ) t z := I * deriv (fun r => u r z) t + Δ (u t) z - (‖u t z‖ ^ 4 : ℝ) * u t z
  let L10 a b (f : ℝ → R3 → ℂ) := ∫⁻ t in Icc a b, ∫⁻ y : R3, ofR (‖f t y‖ ^ 10)
  let B8s (f : R3 → ℂ) := ∫⁻ h : R3, ofR (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ofR (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  let B8 a b (f : ℝ → R3 → ℂ) := ∫⁻ t in Icc a b, B8s (f t)
  let Eres a b u := (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3, ofR (‖fderiv ℝ (Res u t) y (single k 1)‖ ^ (10 / 7 : ℝ))) ^ (28 / 5 : ℝ)
  (∃ C > (0 : ℝ),
    (∀ f : S, ∫⁻ y : R3, ofR (‖f y‖ ^ 6) ≤ ofR C * (ofR (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ f y (single j 1)‖ ^ 2)) ^ (3 : ℝ)) ∧
    (∀ f : S, ∫⁻ y : R3, ofR (‖f y‖ ^ 12) ≤ ofR C * (B8s f) ^ (3 / 2 : ℝ)) ∧
    (∀ (f : R3 → ℂ) (G : R3 → ℝ≥0∞), Measurable f → Measurable G → (∀ h, ∀ᵐ y, ofR ‖f (y + h) - f y‖ ≤ ofR ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, G (y + θ • h)) → B8s f ≤ ofR C * (∫⁻ y, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ))) →
  ∀ E₀ M₆ : ℝ, 0 < E₀ → 0 < M₆ → ∃ η > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ u0, Sc u0 →
    ∀ a b t₁ t₂, -l ≤ a → a ≤ b → b ≤ l → t₁ ∈ Icc a b → t₂ ∈ Icc a b →
      (∀ t ∈ Icc a b, energy (s.u t) ≤ E₀ ∧ kin (u0 t) ≤ M₆) →
      L10 a b u0 ≤ ofR η → B8 a b u0 ≤ ofR η →
      B8 (-l) l (fun t => U (t - t₁) (fun z => s.u t₁ z - u0 t₁ z)) ≤ ofR ε → Eres a b u0 ≤ ofR ε →
      L10 a b s.u ≤ ofR C ∧ B8 (-l) l (fun t => U (t - t₂) (fun z => s.u t₂ z - u0 t₂ z)) ≤ ofR C * (B8 (-l) l (fun t => U (t - t₁) (fun z => s.u t₁ z - u0 t₁ z)) + Eres a b u0)

/-- Global `u0` kinetic/`B8` bounds, free-wave `B8` interpolation, and energy conservation assuming Sobolev and `W^{1,12/5} ↪ B8`. -/
def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ; let ofR := ENNReal.ofReal
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let Sc (u : ℝ → R3 → ℂ) := ContDiff ℝ ∞ (uncurry u) ∧ (∀ t, ∃ h : S, u t = h) ∧ (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u t) y = w t y)
  let kin (f : R3 → ℂ) := (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ f y (single j 1)‖ ^ 2
  let Res (u : ℝ → R3 → ℂ) t z := I * deriv (fun r => u r z) t + Δ (u t) z - (‖u t z‖ ^ 4 : ℝ) * u t z
  let L10 a b (f : ℝ → R3 → ℂ) := ∫⁻ t in Icc a b, ∫⁻ y : R3, ofR (‖f t y‖ ^ 10)
  let B8s (f : R3 → ℂ) := ∫⁻ h : R3, ofR (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ofR (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  let B8 a b (f : ℝ → R3 → ℂ) := ∫⁻ t in Icc a b, B8s (f t)
  let Eres a b u := (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3, ofR (‖fderiv ℝ (Res u t) y (single k 1)‖ ^ (10 / 7 : ℝ))) ^ (28 / 5 : ℝ)
  (∃ C > (0 : ℝ),
    (∀ f : S, ∫⁻ y : R3, ofR (‖f y‖ ^ 6) ≤ ofR C * (ofR (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ f y (single j 1)‖ ^ 2)) ^ (3 : ℝ)) ∧
    (∀ (f : R3 → ℂ) (G : R3 → ℝ≥0∞), Measurable f → Measurable G → (∀ h, ∀ᵐ y, ofR ‖f (y + h) - f y‖ ≤ ofR ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, G (y + θ • h)) → B8s f ≤ ofR C * (∫⁻ y, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ))) →
  ∀ E₀ L₀ : ℝ, 0 < E₀ → 0 < L₀ → ∃ M₆ > (0 : ℝ), ∃ C_u > (0 : ℝ),
    (∀ l > (0 : ℝ), ∀ u0, Sc u0 → ∀ t₀ ∈ Icc (-l) l, energy (u0 t₀) ≤ 2 * E₀ → L10 (-l) l u0 ≤ ofR (2 * L₀) → Eres (-l) l u0 ≤ ofR 1 →
      (∀ t ∈ Icc (-l) l, kin (u0 t) ≤ M₆) ∧ B8 (-l) l u0 ≤ ofR M₆) ∧
    (∀ l > (0 : ℝ), ∀ t₀ ∈ Icc (-l) l, ∀ f₁ f₂ g₁ g₂ : S, (∀ y, f₁ y - f₂ y = g₁ y + g₂ y) → energy f₁ ≤ E₀ → energy f₂ ≤ 2 * E₀ →
      B8 (-l) l (fun t => U (t - t₀) (fun z => g₁ z + g₂ z)) ≤ ofR (C_u * ((∫ t : ℝ, ∫ y, ‖U t g₁ y‖ ^ 10) + (∫ t : ℝ, ∫ y, ‖U t g₂ y‖ ^ 10)) ^ (2 / 5 : ℝ))) ∧
    (∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t₁ t₂, t₁ ∈ Icc (-l) l → t₂ ∈ Icc (-l) l → energy (s.u t₁) = energy (s.u t₂))

/-- 3D Sobolev `Ḣ^1 ↪ L^6`, Besov `B^{1/2}_{4,8} ↪ L^{12}`, and Poincaré-Besov `W^{1,12/5} ↪ B^{1/2}_{4,8}` embeddings. -/
def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ; let ofR := ENNReal.ofReal
  let B8s (f : R3 → ℂ) := ∫⁻ h : R3, ofR (‖h‖ ^ (-(7 : ℝ))) * (∫⁻ y : R3, ofR (‖f (y + h) - f y‖ ^ 4)) ^ (2 : ℝ)
  ∃ C > (0 : ℝ),
    (∀ f : S, ∫⁻ y : R3, ofR (‖f y‖ ^ 6) ≤ ofR C * (ofR (∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ f y (single j 1)‖ ^ 2)) ^ (3 : ℝ)) ∧
    (∀ f : S, ∫⁻ y : R3, ofR (‖f y‖ ^ 12) ≤ ofR C * (B8s f) ^ (3 / 2 : ℝ)) ∧
    (∀ (f : R3 → ℂ) (G : R3 → ℝ≥0∞), Measurable f → Measurable G → (∀ h, ∀ᵐ y, ofR ‖f (y + h) - f y‖ ≤ ofR ‖h‖ * ∫⁻ θ in Icc (0 : ℝ) 1, G (y + θ • h)) → B8s f ≤ ofR C * (∫⁻ y, (G y) ^ (12 / 5 : ℝ)) ^ (10 / 3 : ℝ))


/-- Asymptotically orthogonal nonlinear profile assembly into an approximate NLS solution (lintegral-safe). -/
def H4 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let S := SchwartzMap R3 ℂ
  let μ := (volume : Measure ℝ).prod (volume : Measure R3); let ofR := ENNReal.ofReal
  let U (t : ℝ) (g : R3 → ℂ) := fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
  let Sc (u : ℝ → R3 → ℂ) := ContDiff ℝ ∞ (uncurry u) ∧ (∀ t, ∃ h : S, u t = h) ∧
    (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u t) y = w t y)
  let Res (u : ℝ → R3 → ℂ) (t : ℝ) (z : R3) := I * deriv (fun r => u r z) t + Δ (u t) z - (‖u t z‖ ^ 4 : ℝ) * u t z
  let D (f g : R3 → ℂ) (ε : ℝ) := energy (f - g) ≤ ε ∧ ∫ s, ∫ y, ‖U s (f - g) y‖ ^ 10 ≤ ε
  let Div (a : ℕ → ℝ) := ∀ M, ∃ N, ∀ n ≥ N, M ≤ a n
  ∀ (E₀ L₀ : ℝ), 0 < E₀ → 0 < L₀ → ∀ (J : ℕ) (v : Fin J → ℝ → R3 → ℂ) (φ : Fin J → S)
  (la τ : Fin J → ℕ → ℝ) (x : Fin J → ℕ → R3) (ψ : Fin J → ℕ → S) (Eb : Fin J → ℝ),
  (∀ j, Sc (v j) ∧ (∀ t y, Res (v j) t y = 0) ∧ (∀ t, energy (v j t) ≤ Eb j) ∧
  (∃ M, ∑ k : Fin 3, ∫⁻ p, ofR (‖fderiv ℝ (v j p.1) p.2 (single k 1)‖ ^ (10/3 : ℝ)) ∂μ ≤ ofR M)) →
  ∑ j, Eb j ≤ E₀ → ∑ j, ∫⁻ p, ofR (‖v j p.1 p.2‖ ^ 10) ∂μ ≤ ofR L₀ →
  (∀ j n, 0 < la j n ∧ ∀ y, ψ j n y = U (-τ j n) (fun z => (√(la j n) : ℝ) * φ j (la j n • (z - x j n))) y) →
  (∀ j, (∀ n, τ j n = 0 ∧ ∀ z, v j 0 z = φ j z) ∨
  (Div (fun n => la j n ^ 2 * τ j n) ∧ ∀ ε > 0, ∃ T, ∀ t ≤ -T, D (v j t) (U t (φ j)) ε) ∨
  (Div (fun n => -(la j n ^ 2 * τ j n)) ∧ ∀ ε > 0, ∃ T, ∀ t ≥ T, D (v j t) (U t (φ j)) ε)) →
  (∀ i j, i ≠ j → Div (fun n => la i n / la j n + la j n / la i n + la i n * la j n * |τ i n - τ j n| + √(la i n * la j n) * ‖x i n - x j n‖)) →
  ∀ (l t₀ : ℕ → ℝ), (∀ n, 0 < l n) → ∀ ε > 0, ∃ N, ∀ n ≥ N, let Jn := Icc (-l n) (l n)
  ∃ (u0 : ℝ → R3 → ℂ) (g₀ : S), Sc u0 ∧ (∀ y, g₀ y = u0 (t₀ n) y) ∧ energy (u0 (t₀ n)) ≤ 2 * E₀ ∧
  (∫⁻ t in Jn, ∫⁻ y, ofR (‖u0 t y‖ ^ 10) ≤ ofR (2 * L₀)) ∧ (∫ t, ∫ y, ‖U t ((∑ j, ψ j n) - g₀) y‖ ^ 10 ≤ ε) ∧
  (∑ k : Fin 3, ∫⁻ t in Jn, ∫⁻ y, ofR (‖fderiv ℝ (Res u0 t) y (single k 1)‖ ^ (10/7 : ℝ)) ≤ ofR ε)

section Main
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4.H2 := by
  intro hs1 hs2 hs3 h2 E₀ L₀ hE₀ hL₀
  have h1 :
      let R3 := EuclideanSpace ℝ (Fin 3)
        let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
          exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
        ∀ E₀ L₀ : ℝ, 0 < E₀ → 0 < L₀ → ∃ ε₀ > (0 : ℝ), ∃ C₀ : ℝ,
          ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ t₀ ∈ Icc (-l) l,
          ∀ u0 : ℝ → R3 → ℂ, ∀ w₁ w₂ : SchwartzMap R3 ℂ,
            ContDiff ℝ ∞ (uncurry u0) → (∀ t, ∃ h : SchwartzMap R3 ℂ, u0 t = h) →
            (∃ w : C(ℝ, R3 →₂[volume] R3 →L[ℝ] ℂ), ∀ t, ∀ᵐ y, fderiv ℝ (u0 t) y = w t y) →
            (∀ y, s.u t₀ y - u0 t₀ y = w₁ y + w₂ y) →
            energy (s.u t₀) ≤ E₀ → energy (u0 t₀) ≤ 2 * E₀ →
            (∫⁻ t in Icc (-l) l, ∫⁻ y, ENNReal.ofReal (‖u0 t y‖ ^ 10) ≤ ENNReal.ofReal (2 * L₀)) →
            (∫ t : ℝ, ∫ y, ‖U t w₁ y‖ ^ 10 ≤ ε₀) → (∫ t : ℝ, ∫ y, ‖U t w₂ y‖ ^ 10 ≤ ε₀) →
            (∑ k : Fin 3, ∫⁻ t in Icc (-l) l, ∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (fun z =>
              I * deriv (fun r => u0 r z) t + Δ (u0 t) z - ((‖u0 t z‖ ^ 4 : ℝ) : ℂ) * u0 t z) y (single k 1)‖ ^ (10 / 7 : ℝ)) ≤ ENNReal.ofReal ε₀) →
            L10_local l s.u ≤ C₀ := fun E₀ L₀ hE₀ hL₀ => by
    have h1 := hs1
    have h2 := hs2
    have h3 := hs3
    let R3 := EuclideanSpace ℝ (Fin 3)
    let U : ℝ → (R3 → ℂ) → R3 → ℂ := fun t g => fourierInv (fun ξ =>
      exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier g ξ)
    let kin : (R3 → ℂ) → ℝ := fun f => (1 / 2 : ℝ) * ∑ j : Fin 3, ∫ y : R3, ‖fderiv ℝ f y (single j 1)‖ ^ 2
    let Res : (ℝ → R3 → ℂ) → ℝ → R3 → ℂ := fun u t z =>
      I * deriv (fun r => u r z) t + Δ (u t) z - ((‖u t z‖ ^ 4 : ℝ) : ℂ) * u t z
    let L10 : ℝ → ℝ → (ℝ → R3 → ℂ) → ℝ≥0∞ := fun a b f =>
      ∫⁻ t in Icc a b, ∫⁻ y : R3, ENNReal.ofReal (‖f t y‖ ^ 10)
    let B8 : ℝ → ℝ → (ℝ → R3 → ℂ) → ℝ≥0∞ := fun a b f =>
      ∫⁻ t in Icc a b, ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
        (∫⁻ y : R3, ENNReal.ofReal (‖f t (y + h) - f t y‖ ^ 4)) ^ (2 : ℝ)
    let Eres : ℝ → ℝ → (ℝ → R3 → ℂ) → ℝ≥0∞ := fun a b u =>
      (∑ k : Fin 3, ∫⁻ t in Icc a b, ∫⁻ y : R3,
        ENNReal.ofReal (‖fderiv ℝ (Res u t) y (single k 1)‖ ^ (10 / 7 : ℝ))) ^ (28 / 5 : ℝ)
    obtain ⟨Cemb, hCemb, hsob, hB12, hpoinc⟩ := h3
    obtain ⟨M₆, hM₆, C_u, hCu, hu0_glob, hfree_B8, hE_cons⟩ := h2 ⟨Cemb, hCemb, hsob, hpoinc⟩ E₀ L₀ hE₀ hL₀
    obtain ⟨η_s, hηs, ε_s, hεs, C_s, hCs, hshort⟩ := h1 ⟨Cemb, hCemb, hsob, hB12, hpoinc⟩ E₀ M₆ hE₀ hM₆
    set N : ℕ := Nat.floor ((2 * L₀ + M₆) / η_s) + 1
    have hN_pos : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
    set K : ℝ := C_s + 1
    have hK_gt1 : 1 < K := by linarith
    have hK_pos : 0 < K := by linarith
    set δ : ℝ := ε_s / (2 * K ^ N)
    have hδ_pos : 0 < δ := by positivity
    set ε₀ : ℝ := min 1 (min (δ ^ (5 / 28 : ℝ)) ((δ / C_u) ^ (5 / 2 : ℝ) / 2))
    have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hδ_pos _) (by positivity))
    refine ⟨ε₀, hε₀_pos, 2 * (N : ℝ) * C_s, ?_⟩
    intro l hl s t₀ ht₀ u0 w₁ w₂ hu0_cd hu0_s hu0_c0 hdiff hEs hEu0 hL10_u0 hw₁ hw₂ herr
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    have hε₀_le_d1 : ε₀ ≤ δ ^ (5 / 28 : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    have hε₀_le_d2 : ε₀ ≤ (δ / C_u) ^ (5 / 2 : ℝ) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hEres_le_δ : Eres (-l) l u0 ≤ ENNReal.ofReal δ := by
      dsimp only [Eres]
      have hpow : (ENNReal.ofReal ε₀) ^ (28 / 5 : ℝ) ≤ ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_rpow_of_pos hε₀_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ε₀ ^ (28 / 5 : ℝ) ≤ (δ ^ (5 / 28 : ℝ)) ^ (28 / 5 : ℝ) :=
              Real.rpow_le_rpow hε₀_pos.le hε₀_le_d1 (by norm_num)
          _ = δ := by rw [← Real.rpow_mul hδ_pos.le]; norm_num
      exact (ENNReal.rpow_le_rpow herr (by norm_num)).trans hpow
    have hδ_le_εs : δ ≤ ε_s := by
      have hKN : 1 ≤ K ^ N := one_le_pow₀ hK_gt1.le
      dsimp only [δ]
      exact div_le_self hεs.le (by nlinarith)
    have hEres_le_1 : Eres (-l) l u0 ≤ ENNReal.ofReal 1 := by
      dsimp only [Eres]
      have h1 : (ENNReal.ofReal ε₀) ^ (28 / 5 : ℝ) ≤ ENNReal.ofReal 1 := by
        rw [ENNReal.ofReal_rpow_of_pos hε₀_pos]
        refine ENNReal.ofReal_le_ofReal ?_
        calc ε₀ ^ (28 / 5 : ℝ) ≤ (1 : ℝ) ^ (28 / 5 : ℝ) := Real.rpow_le_rpow hε₀_pos.le hε₀_le1 (by norm_num)
          _ = 1 := Real.one_rpow _
      exact (ENNReal.rpow_le_rpow herr (by norm_num)).trans h1
    obtain ⟨hkin_u0, hB8_u0⟩ := hu0_glob l hl u0 ⟨hu0_cd, hu0_s, hu0_c0⟩ t₀ ht₀ hEu0 hL10_u0 hEres_le_1
    have hE_s_all : ∀ t ∈ Icc (-l) l, energy (s.u t) ≤ E₀ := fun t ht => by
      rw [hE_cons l hl s t t₀ ht ht₀]; exact hEs
    -- Initial free-wave B8 bound at t₀
    let W : ℝ → ℝ≥0∞ := fun τ => B8 (-l) l (fun t y => U (t - τ) (fun z => s.u τ z - u0 τ z) y)
    have hW_t₀ : W t₀ ≤ ENNReal.ofReal δ := by
      obtain ⟨f₁, hf₁⟩ := s.schwartz t₀ ht₀
      obtain ⟨f₂, hf₂⟩ := hu0_s t₀
      have hfdiff : ∀ y : R3, f₁ y - f₂ y = w₁ y + w₂ y := fun y => by
        have h1 := congrFun hf₁ y; have h2 := congrFun hf₂ y
        rw [← h1, ← h2]; exact hdiff y
      have hE1 : energy (f₁ : R3 → ℂ) ≤ E₀ := by rw [← hf₁]; exact hEs
      have hE2 : energy (f₂ : R3 → ℂ) ≤ 2 * E₀ := by rw [← hf₂]; exact hEu0
      have hfb := hfree_B8 l hl t₀ ht₀ f₁ f₂ w₁ w₂ hfdiff hE1 hE2
      have hcongr : (fun t y => U (t - t₀) (fun z => s.u t₀ z - u0 t₀ z) y) =
          (fun t y => U (t - t₀) (fun z => w₁ z + w₂ z) y) := by
        ext t y; congr 1; ext z; exact hdiff z
      dsimp only [W]; rw [hcongr]
      refine hfb.trans (ENNReal.ofReal_le_ofReal ?_)
      have hsum_nn : 0 ≤ (∫ t : ℝ, ∫ y : R3, ‖U t (w₁ : R3 → ℂ) y‖ ^ 10) +
          (∫ t : ℝ, ∫ y : R3, ‖U t (w₂ : R3 → ℂ) y‖ ^ 10) :=
        add_nonneg (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
          (integral_nonneg fun _ => integral_nonneg fun _ => by positivity)
      have hsum_le : (∫ t : ℝ, ∫ y : R3, ‖U t (w₁ : R3 → ℂ) y‖ ^ 10) +
          (∫ t : ℝ, ∫ y : R3, ‖U t (w₂ : R3 → ℂ) y‖ ^ 10) ≤ (δ / C_u) ^ (5 / 2 : ℝ) := by
        linarith [hw₁, hw₂, hε₀_le_d2]
      calc C_u * ((∫ t : ℝ, ∫ y : R3, ‖U t (w₁ : R3 → ℂ) y‖ ^ 10) +
            (∫ t : ℝ, ∫ y : R3, ‖U t (w₂ : R3 → ℂ) y‖ ^ 10)) ^ (2 / 5 : ℝ)
          ≤ C_u * ((δ / C_u) ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hsum_nn hsum_le (by norm_num)) hCu.le
        _ = C_u * (δ / C_u) := by rw [← Real.rpow_mul (by positivity)]; norm_num
        _ = δ := mul_div_cancel₀ δ hCu.ne'
    -- Combined density G for chopping u0 in L10 + B8
    let G1 : ℝ → ℝ≥0∞ := fun t => ∫⁻ y : R3, ENNReal.ofReal (‖u0 t y‖ ^ 10)
    let G2 : ℝ → ℝ≥0∞ := fun t => ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-(7 : ℝ))) *
      (∫⁻ y : R3, ENNReal.ofReal (‖u0 t (y + h) - u0 t y‖ ^ 4)) ^ (2 : ℝ)
    let G : ℝ → ℝ≥0∞ := fun t => G1 t + G2 t
    have hu0_cont : Continuous (uncurry u0) := hu0_cd.continuous
    have hG1_meas : Measurable G1 :=
      ((hu0_cont.norm.pow 10).measurable.ennreal_ofReal).lintegral_prod_right'
    have hG2_meas : Measurable G2 := by
      have hdiff_cont : Continuous (fun p : (ℝ × R3) × R3 => u0 p.1.1 (p.2 + p.1.2) - u0 p.1.1 p.2) :=
        (hu0_cont.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.add (continuous_snd.comp continuous_fst)))).sub
          (hu0_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      have hinner : Measurable (fun q : ℝ × R3 => ∫⁻ y : R3, ENNReal.ofReal (‖u0 q.1 (y + q.2) - u0 q.1 y‖ ^ 4)) :=
        ((hdiff_cont.norm.pow 4).measurable.ennreal_ofReal).lintegral_prod_right'
      have hwt : Measurable (fun q : ℝ × R3 => ENNReal.ofReal (‖q.2‖ ^ (-(7 : ℝ)))) :=
        (continuous_snd.norm.measurable.pow_const (-(7 : ℝ))).ennreal_ofReal
      exact (hwt.mul (hinner.pow_const (2 : ℝ))).lintegral_prod_right'
    have hG_meas : Measurable G := hG1_meas.add hG2_meas
    have hG_tot : ∫⁻ t in Icc (-l) l, G t ≤ ENNReal.ofReal ((N : ℝ) * η_s) := by
      have hadd : ∫⁻ t in Icc (-l) l, G t = L10 (-l) l u0 + B8 (-l) l u0 :=
        lintegral_add_left hG1_meas _
      rw [hadd]
      refine (add_le_add hL10_u0 hB8_u0).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) hM₆.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hfl : (2 * L₀ + M₆) / η_s < (N : ℝ) := by
        dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
      exact (le_of_lt ((div_lt_iff₀ hηs).mp hfl))
    have hEres_sub : ∀ a b : ℝ, -l ≤ a → b ≤ l → Eres a b u0 ≤ Eres (-l) l u0 := fun a b ha hb => by
      refine ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ => ?_) (by norm_num)
      exact lintegral_mono_set (Icc_subset_Icc ha hb)
    -- Forward pass on [t₀, l]
    have hG_fwd : ∫⁻ t in Icc t₀ l, G t ≤ ENNReal.ofReal (((Nat.floor ((2 * L₀ + M₆) / η_s) + 1 : ℕ) : ℝ) * η_s) :=
      (lintegral_mono_set (Icc_subset_Icc_left ht₀.1)).trans hG_tot
    obtain ⟨rf, hrf0, hrfN, hrf_mono, hrf_int⟩ :=
      chop_Icc_lintegral_aux hG_meas hηs (Nat.floor ((2 * L₀ + M₆) / η_s)) t₀ l ht₀.2 hG_fwd
    have hrf_mem : ∀ i : Fin (N + 1), rf i ∈ Icc t₀ l := by
      have hstep : ∀ (m : ℕ) (hm : m ≤ N), t₀ ≤ rf ⟨m, Nat.lt_succ_of_le hm⟩ := by
        intro m; induction m with
        | zero => intro _; simpa [hrf0]
        | succ k ih =>
          intro hk
          exact (ih (Nat.le_of_succ_le hk)).trans (hrf_mono ⟨k, hk⟩)
      have hstep2 : ∀ (m : ℕ) (hm : m ≤ N), rf ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩ ≤ l := by
        intro m; induction m with
        | zero =>
          intro _
          have h : (⟨N - 0, Nat.lt_succ_of_le (Nat.sub_le N 0)⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := by ext; simp
          rw [h, hrfN]
        | succ k ih =>
          intro hk
          have h1 : N - (k + 1) < N := Nat.sub_lt (by omega) (Nat.succ_pos k)
          have h2 : N - (k + 1) + 1 = N - k := by omega
          have hm := hrf_mono ⟨N - (k + 1), h1⟩
          have h3 := ih (Nat.le_of_succ_le hk)
          have heq : (⟨N - (k + 1), h1⟩ : Fin N).succ = ⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩ := by
            ext; exact h2
          rw [heq] at hm
          exact hm.trans h3
      intro i
      refine ⟨hstep i.1 (Nat.lt_succ_iff.mp i.2), ?_⟩
      have hle : N - i.1 ≤ N := Nat.sub_le N i.1
      have h3 := hstep2 (N - i.1) hle
      have heq : (⟨N - (N - i.1), Nat.lt_succ_of_le (Nat.sub_le N (N - i.1))⟩ : Fin (N + 1)) = i := by
        ext; exact Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2)
      rwa [heq] at h3
    have hfwd_ind : ∀ (k : ℕ) (hk : k ≤ N),
        L10 t₀ (rf ⟨k, Nat.lt_succ_of_le hk⟩) s.u ≤ ENNReal.ofReal ((k : ℝ) * C_s) ∧
        W (rf ⟨k, Nat.lt_succ_of_le hk⟩) + Eres (-l) l u0 ≤ ENNReal.ofReal (2 * K ^ k * δ) := by
      intro k; induction k with
      | zero =>
        intro _
        have hr0 : rf ⟨0, Nat.zero_lt_succ N⟩ = t₀ := hrf0
        rw [hr0]
        refine ⟨by simp [L10, lintegral_Icc_self_zero], ?_⟩
        refine (add_le_add hW_t₀ hEres_le_δ).trans ?_
        rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      | succ m ih =>
        intro hm
        obtain ⟨hL_prev, hW_prev⟩ := ih (Nat.le_of_succ_le hm)
        set a := rf ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
        set b := rf ⟨m + 1, Nat.lt_succ_of_le hm⟩
        have hab : a ≤ b := hrf_mono ⟨m, hm⟩
        have ha_mem := hrf_mem ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩
        have hb_mem := hrf_mem ⟨m + 1, Nat.lt_succ_of_le hm⟩
        have hG_ab : L10 a b u0 + B8 a b u0 ≤ ENNReal.ofReal η_s := by
          rw [← lintegral_add_left hG1_meas _]
          exact hrf_int ⟨m, hm⟩
        have hK_le : 2 * K ^ m * δ ≤ ε_s := by
          have hp : K ^ m ≤ K ^ N := pow_le_pow_right₀ hK_gt1.le (Nat.le_of_succ_le hm)
          dsimp only [δ]
          have hden : 0 < 2 * K ^ N := by positivity
          calc 2 * K ^ m * (ε_s / (2 * K ^ N)) = (K ^ m / K ^ N) * ε_s := by field_simp
            _ ≤ 1 * ε_s := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hp) hεs.le
            _ = ε_s := one_mul _
        have hWa : W a ≤ ENNReal.ofReal ε_s :=
          (le_self_add.trans hW_prev).trans (ENNReal.ofReal_le_ofReal hK_le)
        have hEab_le : Eres a b u0 ≤ Eres (-l) l u0 := hEres_sub a b (ht₀.1.trans ha_mem.1) hb_mem.2
        have hEab_εs : Eres a b u0 ≤ ENNReal.ofReal ε_s :=
          hEab_le.trans (hEres_le_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_εs))
        obtain ⟨hL_ab, hWb⟩ := hshort l hl s u0 ⟨hu0_cd, hu0_s, hu0_c0⟩ a b a b
          (ht₀.1.trans ha_mem.1) hab hb_mem.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
          (fun t ht => ⟨hE_s_all t ⟨(ht₀.1.trans ha_mem.1).trans ht.1, ht.2.trans hb_mem.2⟩,
            hkin_u0 t ⟨(ht₀.1.trans ha_mem.1).trans ht.1, ht.2.trans hb_mem.2⟩⟩)
          (le_self_add.trans hG_ab) (le_add_self.trans hG_ab) hWa hEab_εs
        refine ⟨?_, ?_⟩
        · have hsp : L10 t₀ b s.u = L10 t₀ a s.u + L10 a b s.u := lintegral_Icc_split ha_mem.1 hab
          rw [hsp]
          refine (add_le_add hL_prev hL_ab).trans ?_
          rw [← ENNReal.ofReal_add (by positivity) hCs.le]
          exact ENNReal.ofReal_le_ofReal (by push_cast; ring_nf; exact le_rfl)
        · have hWb' : W b ≤ ENNReal.ofReal C_s * ENNReal.ofReal (2 * K ^ m * δ) :=
            hWb.trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hEab_le).trans hW_prev) zero_le)
          have hEr' : Eres (-l) l u0 ≤ ENNReal.ofReal 1 * ENNReal.ofReal (2 * K ^ m * δ) := by
            rw [ENNReal.ofReal_one, one_mul]
            exact hEres_le_δ.trans (ENNReal.ofReal_le_ofReal (by
              have h1 : 1 ≤ K ^ m := one_le_pow₀ hK_gt1.le
              nlinarith))
          refine (add_le_add hWb' hEr').trans ?_
          rw [← add_mul, ← ENNReal.ofReal_add hCs.le zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [K]; ring_nf; exact le_rfl)
    have hL10_fwd : L10 t₀ l s.u ≤ ENNReal.ofReal ((N : ℝ) * C_s) := by
      have h := (hfwd_ind N le_rfl).1
      rwa [hrfN] at h
    -- Backward pass on [-l, t₀]
    have hG_bwd : ∫⁻ t in Icc (-l) t₀, G t ≤ ENNReal.ofReal (((Nat.floor ((2 * L₀ + M₆) / η_s) + 1 : ℕ) : ℝ) * η_s) :=
      (lintegral_mono_set (Icc_subset_Icc_right ht₀.2)).trans hG_tot
    obtain ⟨qb, hqb0, hqbN, hqb_mono, hqb_int⟩ :=
      chop_Icc_lintegral_aux hG_meas hηs (Nat.floor ((2 * L₀ + M₆) / η_s)) (-l) t₀ ht₀.1 hG_bwd
    have hqb_mem : ∀ i : Fin (N + 1), qb i ∈ Icc (-l) t₀ := by
      have hstep : ∀ (m : ℕ) (hm : m ≤ N), -l ≤ qb ⟨m, Nat.lt_succ_of_le hm⟩ := by
        intro m; induction m with
        | zero => intro _; simpa [hqb0]
        | succ k ih =>
          intro hk
          exact (ih (Nat.le_of_succ_le hk)).trans (hqb_mono ⟨k, hk⟩)
      have hstep2 : ∀ (m : ℕ) (hm : m ≤ N), qb ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩ ≤ t₀ := by
        intro m; induction m with
        | zero =>
          intro _
          have h : (⟨N - 0, Nat.lt_succ_of_le (Nat.sub_le N 0)⟩ : Fin (N + 1)) = ⟨N, Nat.lt_succ_self N⟩ := by ext; simp
          rw [h, hqbN]
        | succ k ih =>
          intro hk
          have h1 : N - (k + 1) < N := Nat.sub_lt (by omega) (Nat.succ_pos k)
          have h2 : N - (k + 1) + 1 = N - k := by omega
          have hm := hqb_mono ⟨N - (k + 1), h1⟩
          have h3 := ih (Nat.le_of_succ_le hk)
          have heq : (⟨N - (k + 1), h1⟩ : Fin N).succ = ⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩ := by
            ext; exact h2
          rw [heq] at hm
          exact hm.trans h3
      intro i
      refine ⟨hstep i.1 (Nat.lt_succ_iff.mp i.2), ?_⟩
      have hle : N - i.1 ≤ N := Nat.sub_le N i.1
      have h3 := hstep2 (N - i.1) hle
      have heq : (⟨N - (N - i.1), Nat.lt_succ_of_le (Nat.sub_le N (N - i.1))⟩ : Fin (N + 1)) = i := by
        ext; exact Nat.sub_sub_self (Nat.lt_succ_iff.mp i.2)
      rwa [heq] at h3
    have hbwd_ind : ∀ (k : ℕ) (hk : k ≤ N),
        L10 (qb ⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩) t₀ s.u ≤ ENNReal.ofReal ((k : ℝ) * C_s) ∧
        W (qb ⟨N - k, Nat.lt_succ_of_le (Nat.sub_le N k)⟩) + Eres (-l) l u0 ≤ ENNReal.ofReal (2 * K ^ k * δ) := by
      intro k; induction k with
      | zero =>
        intro _
        have hq0 : qb ⟨N - 0, Nat.lt_succ_of_le (Nat.sub_le N 0)⟩ = t₀ := hqbN
        rw [hq0]
        refine ⟨by simp [L10, lintegral_Icc_self_zero], ?_⟩
        refine (add_le_add hW_t₀ hEres_le_δ).trans ?_
        rw [← ENNReal.ofReal_add hδ_pos.le hδ_pos.le]
        exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
      | succ m ih =>
        intro hm
        obtain ⟨hL_prev, hW_prev⟩ := ih (Nat.le_of_succ_le hm)
        have hidx : N - (m + 1) < N := Nat.sub_lt (by omega) (Nat.succ_pos m)
        have hidx_eq : N - (m + 1) + 1 = N - m := by omega
        set a := qb ⟨N - (m + 1), Nat.lt_succ_of_le (Nat.sub_le N (m + 1))⟩
        set b := qb ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩
        have hab : a ≤ b := by
          have hm' := hqb_mono ⟨N - (m + 1), hidx⟩
          have heq : (⟨N - (m + 1), hidx⟩ : Fin N).succ = ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩ := by
            ext; exact hidx_eq
          rwa [heq] at hm'
        have ha_mem := hqb_mem ⟨N - (m + 1), Nat.lt_succ_of_le (Nat.sub_le N (m + 1))⟩
        have hb_mem := hqb_mem ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩
        have hG_ab : L10 a b u0 + B8 a b u0 ≤ ENNReal.ofReal η_s := by
          rw [← lintegral_add_left hG1_meas _]
          have hi' := hqb_int ⟨N - (m + 1), hidx⟩
          have heq : (⟨N - (m + 1), hidx⟩ : Fin N).succ = ⟨N - m, Nat.lt_succ_of_le (Nat.sub_le N m)⟩ := by
            ext; exact hidx_eq
          rwa [heq] at hi'
        have hK_le : 2 * K ^ m * δ ≤ ε_s := by
          have hp : K ^ m ≤ K ^ N := pow_le_pow_right₀ hK_gt1.le (Nat.le_of_succ_le hm)
          dsimp only [δ]
          calc 2 * K ^ m * (ε_s / (2 * K ^ N)) = (K ^ m / K ^ N) * ε_s := by field_simp
            _ ≤ 1 * ε_s := mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hp) hεs.le
            _ = ε_s := one_mul _
        have hWb : W b ≤ ENNReal.ofReal ε_s :=
          (le_self_add.trans hW_prev).trans (ENNReal.ofReal_le_ofReal hK_le)
        have hEab_le : Eres a b u0 ≤ Eres (-l) l u0 := hEres_sub a b ha_mem.1 (hb_mem.2.trans ht₀.2)
        have hEab_εs : Eres a b u0 ≤ ENNReal.ofReal ε_s :=
          hEab_le.trans (hEres_le_δ.trans (ENNReal.ofReal_le_ofReal hδ_le_εs))
        obtain ⟨hL_ab, hWa⟩ := hshort l hl s u0 ⟨hu0_cd, hu0_s, hu0_c0⟩ a b b a
          ha_mem.1 hab (hb_mem.2.trans ht₀.2) ⟨hab, le_rfl⟩ ⟨le_rfl, hab⟩
          (fun t ht => ⟨hE_s_all t ⟨ha_mem.1.trans ht.1, ht.2.trans (hb_mem.2.trans ht₀.2)⟩,
            hkin_u0 t ⟨ha_mem.1.trans ht.1, ht.2.trans (hb_mem.2.trans ht₀.2)⟩⟩)
          (le_self_add.trans hG_ab) (le_add_self.trans hG_ab) hWb hEab_εs
        refine ⟨?_, ?_⟩
        · have hsp : L10 a t₀ s.u = L10 a b s.u + L10 b t₀ s.u := lintegral_Icc_split hab hb_mem.2
          rw [hsp]
          refine (add_le_add hL_ab hL_prev).trans ?_
          rw [← ENNReal.ofReal_add hCs.le (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by push_cast; ring_nf; exact le_rfl)
        · have hWa' : W a ≤ ENNReal.ofReal C_s * ENNReal.ofReal (2 * K ^ m * δ) :=
            hWa.trans (mul_le_mul_of_nonneg_left ((add_le_add le_rfl hEab_le).trans hW_prev) zero_le)
          have hEr' : Eres (-l) l u0 ≤ ENNReal.ofReal 1 * ENNReal.ofReal (2 * K ^ m * δ) := by
            rw [ENNReal.ofReal_one, one_mul]
            exact hEres_le_δ.trans (ENNReal.ofReal_le_ofReal (by
              have h1 : 1 ≤ K ^ m := one_le_pow₀ hK_gt1.le
              nlinarith))
          refine (add_le_add hWa' hEr').trans ?_
          rw [← add_mul, ← ENNReal.ofReal_add hCs.le zero_le_one, ← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by dsimp only [K]; ring_nf; exact le_rfl)
    have hL10_bwd : L10 (-l) t₀ s.u ≤ ENNReal.ofReal ((N : ℝ) * C_s) := by
      have h := (hbwd_ind N le_rfl).1
      have hqN : qb ⟨N - N, Nat.lt_succ_of_le (Nat.sub_le N N)⟩ = -l := by
        have : (⟨N - N, Nat.lt_succ_of_le (Nat.sub_le N N)⟩ : Fin (N + 1)) = 0 := by ext; simp
        rw [this, hqb0]
      rwa [hqN] at h
    have hL10_all : L10 (-l) l s.u ≤ ENNReal.ofReal (2 * (N : ℝ) * C_s) := by
      have hsp : L10 (-l) l s.u = L10 (-l) t₀ s.u + L10 t₀ l s.u := lintegral_Icc_split ht₀.1 ht₀.2
      rw [hsp]
      refine (add_le_add hL10_bwd hL10_fwd).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; exact le_rfl)
    -- Convert ENNReal lintegral bound to Bochner L10_local bound
    dsimp only [L10_local]
    have hfin_all : L10 (-l) l s.u ≠ ⊤ := (lt_of_le_of_lt hL10_all ENNReal.ofReal_lt_top).ne
    calc ∫ t in Icc (-l) l, ∫ y : R3, ‖s.u t y‖ ^ 10
        ≤ (∫⁻ t in Icc (-l) l, ENNReal.ofReal (∫ y : R3, ‖s.u t y‖ ^ 10)).toReal :=
          integral_le_lintegral_toReal (fun _ => integral_nonneg fun _ => by positivity)
      _ ≤ (L10 (-l) l s.u).toReal := by
          refine ENNReal.toReal_mono hfin_all (lintegral_mono fun t => ?_)
          exact (ENNReal.ofReal_le_ofReal (integral_le_lintegral_toReal (fun _ => by positivity))).trans
            ENNReal.ofReal_toReal_le
      _ ≤ (ENNReal.ofReal (2 * (N : ℝ) * C_s)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hL10_all
      _ = 2 * (N : ℝ) * C_s := ENNReal.toReal_ofReal (by positivity)

  obtain ⟨ε₀, hε₀, C₀, hstab⟩ := h1 E₀ L₀ hE₀ hL₀
  refine ⟨ε₀, hε₀, C₀, ?_⟩
  intro J v φ lam τ x ψ E_b hv hEb hL10 hψ hτ horth l hl s t₀ ht₀ f hf hf_E hrem
  have hτ' : ∀ j, (∀ n, τ j n = 0 ∧ ∀ z, v j 0 z = φ j z) ∨
      ((∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ lam j n ^ 2 * τ j n) ∧
       (∀ ε > (0 : ℝ), ∃ T, ∀ t ≤ -T,
         energy (fun z => v j t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ j : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ≤ ε ∧
         ∫ s : ℝ, ∫ y, ‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (fun z => v j t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ j : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε)) ∨
      ((∀ M : ℝ, ∃ N, ∀ n ≥ N, M ≤ -(lam j n ^ 2 * τ j n)) ∧
       (∀ ε > (0 : ℝ), ∃ T, ∀ t ≥ T,
         energy (fun z => v j t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ j : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ≤ ε ∧
         ∫ s : ℝ, ∫ y, ‖fourierInv (fun ξ => exp ((-(4 * π ^ 2 * s * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (fun z => v j t z - fourierInv (fun ξ => exp ((-(4 * π ^ 2 * t * ‖ξ‖ ^ 2) : ℝ) * I) * fourier (φ j : EuclideanSpace ℝ (Fin 3) → ℂ) ξ) z) ξ) y‖ ^ 10 ≤ ε)) := by
    intro j
    rcases hτ j with h0 | h1 | h2'
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨fun M => ?_, h2'.2⟩)
      obtain ⟨N, hN⟩ := h2'.1 M
      exact ⟨N, fun n hn => by linarith [hN n hn]⟩
  obtain ⟨N₀, hN₀⟩ := h2 E₀ L₀ hE₀ hL₀ J v φ lam τ x ψ E_b
    (fun j => ⟨⟨(hv j).1, (hv j).2.1, (hv j).2.2.1⟩, fun t y => sub_eq_zero.mpr ((hv j).2.2.2.1 t y),
      (hv j).2.2.2.2.1, (hv j).2.2.2.2.2⟩)
    hEb hL10 hψ hτ' horth l t₀ hl ε₀ hε₀
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨u0, g₀, ⟨hu0_cd, hu0_s, hu0_c0⟩, hg₀, hE_u0, hL10_u0, hinit_u0, herr_u0⟩ := hN₀ n hn
  refine hstab (l n) (hl n) (s n) (t₀ n) (ht₀ n) u0 (f n - ∑ j, ψ j n) ((∑ j, ψ j n) - g₀)
    hu0_cd hu0_s hu0_c0 ?_ (by rw [← hf n]; exact hf_E n) hE_u0 hL10_u0 (hrem n) hinit_u0 herr_u0
  intro y
  have hf_y : (s n).u (t₀ n) y = (f n : EuclideanSpace ℝ (Fin 3) → ℂ) y := (congrFun (hf n) y).symm
  rw [hf_y, ← hg₀ y]
  change (f n : EuclideanSpace ℝ (Fin 3) → ℂ) y - (g₀ : EuclideanSpace ℝ (Fin 3) → ℂ) y =
    ((f n : EuclideanSpace ℝ (Fin 3) → ℂ) y - ((∑ j : Fin J, ψ j n : SchwartzMap _ ℂ) : _ → ℂ) y) +
    (((∑ j : Fin J, ψ j n : SchwartzMap _ ℂ) : _ → ℂ) y - (g₀ : EuclideanSpace ℝ (Fin 3) → ℂ) y)
  ring


end Main

end OMA.R_NLSCritical_NLS_apriori_R1_H2_R1_H1_R1_H1_R1_H4_R4_H2_R1
