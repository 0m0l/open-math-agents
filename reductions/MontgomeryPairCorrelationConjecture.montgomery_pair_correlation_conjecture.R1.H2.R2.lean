import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1

/-
Average each interval endpoint independently over a short interval. On a
finite weighted spacing measure, this replaces a sharp indicator by a
continuous trapezoidal test. Upper and lower asymptotic bounds for such
tests squeeze the original closed-interval count without a separate
assumption about exact-spacing atoms.
-/

namespace OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R2

open Filter Set MontgomeryPairCorrelationConjecture
open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1
open scoped Topology

private noncomputable def normalizedCount (T a b : ℝ) : ℝ :=
  (zetaPairCorrelationCount T a b : ℝ) / ((T / (2 * Real.pi)) * Real.log T)

private noncomputable def kernelMass (a b : ℝ) : ℝ :=
  ∫ u in a..b, guePairKernel u

private noncomputable def endpointAverage (f : ℝ → ℝ → ℝ) (a b h : ℝ) : ℝ :=
  (∫ s in a..a+h, ∫ t in b..b+h, f s t) / h ^ 2

private theorem count_antitone (T : ℝ) (hT : 1 < T) (b : ℝ) :
    Antitone fun a => normalizedCount T a b := by
  have hd : 0 ≤ (T / (2 * Real.pi)) * Real.log T :=
    mul_nonneg (by positivity [show 0 < T by linarith]) (Real.log_pos hT).le
  intro a s has
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast zetaPairCorrelationCount_mono hT has (le_refl b)) hd

private theorem count_monotone (T : ℝ) (hT : 1 < T) (a : ℝ) :
    Monotone fun b => normalizedCount T a b := by
  have hd : 0 ≤ (T / (2 * Real.pi)) * Real.log T :=
    mul_nonneg (by positivity [show 0 < T by linarith]) (Real.log_pos hT).le
  intro b t hbt
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast zetaPairCorrelationCount_mono hT (le_refl a) hbt) hd

private theorem kernel_add (a b c : ℝ) :
    kernelMass a b + kernelMass b c = kernelMass a c :=
  intervalIntegral.integral_add_adjacent_intervals
    (guePairKernel_intervalIntegrable a b) (guePairKernel_intervalIntegrable b c)

private theorem kernel_antitone (b : ℝ) : Antitone fun a => kernelMass a b := by
  intro a s has
  have h := gueIntegral_nonneg has
  change 0 ≤ kernelMass a s at h
  linarith [kernel_add a s b]

private theorem kernel_monotone (a : ℝ) : Monotone fun b => kernelMass a b := by
  intro b t hbt
  have h := gueIntegral_nonneg hbt
  change 0 ≤ kernelMass b t at h
  linarith [kernel_add a b t]

private theorem integral_const_interval (a h c : ℝ) :
    (∫ _ in a..a+h, c) = h * c := by
  simp [intervalIntegral.integral_const, smul_eq_mul]

private theorem average_bounds {f : ℝ → ℝ → ℝ} (anti : ∀ b, Antitone fun a => f a b)
    (mono : ∀ a, Monotone fun b => f a b)
    {a b h c d : ℝ} (hh : 0 < h)
    (hlo : ∀ s ∈ Icc a (a + h), ∀ t ∈ Icc b (b + h), c ≤ f s t)
    (hhi : ∀ s ∈ Icc a (a + h), ∀ t ∈ Icc b (b + h), f s t ≤ d) :
    c ≤ endpointAverage f a b h ∧ endpointAverage f a b h ≤ d := by
  have ha : a ≤ a + h := by linarith
  have hb : b ≤ b + h := by linarith
  let inner (s : ℝ) := ∫ t in b..b+h, f s t
  have hanti : Antitone inner := by
    intro s t hst
    exact intervalIntegral.integral_mono_on hb (mono t).intervalIntegrable
      (mono s).intervalIntegrable (fun u _ => anti u hst)
  have hc (s : ℝ) (hs : s ∈ Icc a (a + h)) : h * c ≤ inner s := by
    rw [← integral_const_interval b h c]
    exact intervalIntegral.integral_mono_on hb intervalIntegrable_const
      (mono s).intervalIntegrable (hlo s hs)
  have hd (s : ℝ) (hs : s ∈ Icc a (a + h)) : inner s ≤ h * d := by
    rw [← integral_const_interval b h d]
    exact intervalIntegral.integral_mono_on hb (mono s).intervalIntegrable
      intervalIntegrable_const (hhi s hs)
  have hclo := intervalIntegral.integral_mono_on ha
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := h * c)) hanti.intervalIntegrable hc
  have hdhi := intervalIntegral.integral_mono_on ha
    hanti.intervalIntegrable (intervalIntegrable_const (μ := MeasureTheory.volume) (c := h * d)) hd
  rw [integral_const_interval] at hclo hdhi
  unfold endpointAverage
  change c ≤ (∫ s in a..a+h, inner s) / h^2 ∧ (∫ s in a..a+h, inner s) / h^2 ≤ d
  exact ⟨(le_div_iff₀ (sq_pos_of_pos hh)).2 (by nlinarith only [hclo]),
    (div_le_iff₀ (sq_pos_of_pos hh)).2 (by nlinarith only [hdhi])⟩

private theorem corner_bounds {f : ℝ → ℝ → ℝ} (anti : ∀ b, Antitone fun a => f a b)
    (mono : ∀ a, Monotone fun b => f a b)
    {a b h : ℝ} (hh : 0 < h) :
    f (a + h) b ≤ endpointAverage f a b h ∧ endpointAverage f a b h ≤ f a (b + h) :=
  average_bounds anti mono hh
    (fun s hs _t ht => (anti b hs.2).trans (mono s ht.1))
    (fun s hs _t ht => (mono s ht.2).trans (anti (b + h) hs.1))

private theorem kernel_widen (a b h : ℝ) (hh : 0 ≤ h) :
    kernelMass (a - h) (b + h) ≤ kernelMass a b + 2 * h := by
  have h₁ := gueIntegral_le_sub (show a - h ≤ a by linarith)
  have h₂ := gueIntegral_le_sub (show b ≤ b + h by linarith)
  change kernelMass (a - h) a ≤ a - (a - h) at h₁
  change kernelMass b (b + h) ≤ b + h - b at h₂
  linarith [kernel_add (a - h) a b, kernel_add (a - h) b (b + h)]

private theorem kernel_narrow (a b h : ℝ) (hh : 0 ≤ h) :
    kernelMass a b - 2 * h ≤ kernelMass (a + h) (b - h) := by
  have h₁ := gueIntegral_le_sub (show a ≤ a + h by linarith)
  have h₂ := gueIntegral_le_sub (show b - h ≤ b by linarith)
  change kernelMass a (a + h) ≤ a + h - a at h₁
  change kernelMass (b - h) b ≤ b - (b - h) at h₂
  linarith [kernel_add a (a + h) (b - h), kernel_add a (b - h) b]

/-- Upper asymptotic bounds for trapezoidal tests with positive support. -/
def H1 : Prop := RiemannHypothesis →
  ∀ a b h ε : ℝ, 0 < a → a + h < b → 0 < h → 0 < ε →
    ∀ᶠ T : ℝ in atTop,
      endpointAverage (normalizedCount T) a b h ≤ endpointAverage kernelMass a b h + ε

/-- Lower asymptotic bounds for the same family of tests. -/
def H2 : Prop := RiemannHypothesis →
  ∀ a b h ε : ℝ, 0 < a → a + h < b → 0 < h → 0 < ε →
    ∀ᶠ T : ℝ in atTop,
      endpointAverage kernelMass a b h - ε ≤ endpointAverage (normalizedCount T) a b h

theorem main : H1 → H2 →
    OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1.H2 := by
  intro hUpper hLower hRH q r hq hqr
  let a : ℝ := q
  let b : ℝ := r
  have ha : (1 : ℝ) ≤ a := by
    change (1 : ℝ) ≤ (q : ℝ)
    exact_mod_cast hq
  have hab : a < b := by
    change (q : ℝ) < (r : ℝ)
    exact_mod_cast hqr
  change Tendsto (fun T => normalizedCount T a b) atTop (𝓝 (kernelMass a b))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let h := min (ε / 8) (min (a / 2) ((b - a) / 4))
  have hh : 0 < h := lt_min (by positivity) (lt_min (by linarith) (by linarith))
  have h₁ : h ≤ ε / 8 := min_le_left _ _
  have h₂ : h ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : h ≤ (b - a) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hu := hUpper hRH (a - h) b h (ε / 4) (by linarith) (by linarith) hh (by positivity)
  have hl := hLower hRH a (b - h) h (ε / 4) (by linarith) (by linarith) hh (by positivity)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hu, hl] with T hT hUT hLT
  have upper := (corner_bounds (count_antitone T hT) (count_monotone T hT)
    (a := a - h) (b := b) hh).1
  rw [sub_add_cancel] at upper
  have lower := (corner_bounds (count_antitone T hT) (count_monotone T hT)
    (a := a) (b := b - h) hh).2
  rw [sub_add_cancel] at lower
  have upperK := (corner_bounds kernel_antitone kernel_monotone
    (a := a - h) (b := b) hh).2
  have lowerK := (corner_bounds kernel_antitone kernel_monotone
    (a := a) (b := b - h) hh).1
  have hWide := kernel_widen a b h hh.le
  have hNarrow := kernel_narrow a b h hh.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R2
