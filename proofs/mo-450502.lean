import OMAStatements.S_mo_450502
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
Proof of the backward comparison principle:

Let `h(s) = f(s) - g(s)`. Then `h(t) = 0`, and whenever `s ∈ [0, t]` and `h(s) = 0`, we have
`h'(s) = b⁻(s, f(s)) - b⁺(s, f(s)) < 0`.
Suppose for contradiction that `h(s₀) < 0` for some `s₀ ∈ [0, t]`.
1. Since `h(t) = 0` and `h'(t) < 0`, `h(s) > 0` for all `s ∈ (t - δ, t)` for some `δ > 0`.
2. Let `ε = min (δ / 2) ((t - s₀) / 2) > 0` and `K = {s ∈ [s₀, t - ε] | h s ≤ 0}`.
   Since `h` is continuous on `[s₀, t - ε]`, `K` is closed, nonempty (`s₀ ∈ K`), and bounded above,
   so `s₁ := sSup K ∈ K`, giving `h(s₁) ≤ 0` and `s₀ ≤ s₁ ≤ t - ε < t`.
3. For every `s ∈ (s₁, t)`, `h(s) > 0`; by continuity of `h` at `s₁`, `h(s₁) ≥ 0`, hence
   `h(s₁) = 0`.
4. Then `h'(s₁) < 0`, so `h(s) < 0` for `s > s₁` sufficiently close to `s₁`, contradicting
   `h(s) > 0` on `(s₁, t)`.
-/

namespace OMA.P_mo_450502

private lemma exists_pos_left_of_hasDerivAt_neg {h : ℝ → ℝ} {a d : ℝ}
    (hh : HasDerivAt h d a) (ha : h a = 0) (hd : d < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, a - δ < s → s < a → 0 < h s := by
  have htend := hasDerivAt_iff_tendsto_slope.mp hh
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hball⟩ := htend (-d) (by linarith)
  refine ⟨δ, hδ, fun s hs1 hs2 => ?_⟩
  have hne : s ≠ a := ne_of_lt hs2
  have hdist : dist s a < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hslope := hball hne hdist
  rw [Real.dist_eq, slope_def_field, ha, sub_zero, abs_lt] at hslope
  have hneg : h s / (s - a) < 0 := by linarith
  have hden : s - a < 0 := by linarith
  have hmul := mul_pos_of_neg_of_neg hneg hden
  rwa [div_mul_cancel₀ _ (ne_of_lt hden)] at hmul

private lemma exists_neg_right_of_hasDerivAt_neg {h : ℝ → ℝ} {a d : ℝ}
    (hh : HasDerivAt h d a) (ha : h a = 0) (hd : d < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, a < s → s < a + δ → h s < 0 := by
  have htend := hasDerivAt_iff_tendsto_slope.mp hh
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hball⟩ := htend (-d) (by linarith)
  refine ⟨δ, hδ, fun s hs1 hs2 => ?_⟩
  have hne : s ≠ a := ne_of_gt hs1
  have hdist : dist s a < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hslope := hball hne hdist
  rw [Real.dist_eq, slope_def_field, ha, sub_zero, abs_lt] at hslope
  have hneg : h s / (s - a) < 0 := by linarith
  have hden : 0 < s - a := by linarith
  have hmul := mul_neg_of_neg_of_pos hneg hden
  rwa [div_mul_cancel₀ _ (ne_of_gt hden)] at hmul

end OMA.P_mo_450502

open OMA.P_mo_450502

theorem OMA.solution : type_of% @OMA.S_mo_450502.main := by
  intro t b₁ b₂ f g ht hb hf hg hft s₀ hs₀
  let h : ℝ → ℝ := fun s => f s - g s
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt h (b₁ s (f s) - b₂ s (g s)) s :=
    fun s hs => (hf s hs).sub (hg s hs)
  have hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) t) :=
    fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt
  have hht : h t = 0 := sub_eq_zero.mpr hft
  have hht_neg : b₁ t (f t) - b₂ t (g t) < 0 := by
    rw [hft]
    exact sub_neg.mpr (hb t (g t))
  by_contra hlt
  push Not at hlt
  have hs₀_neg : h s₀ < 0 := sub_neg.mpr hlt
  have hs₀_lt_t : s₀ < t := lt_of_le_of_ne hs₀.2 fun heq => by
    rw [heq, hht] at hs₀_neg
    linarith
  obtain ⟨δ, hδ, hpos_left⟩ :=
    exists_pos_left_of_hasDerivAt_neg (hh_deriv t ⟨ht, le_rfl⟩) hht hht_neg
  let ε : ℝ := min (δ / 2) ((t - s₀) / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
  have hε_le_δ : ε ≤ δ / 2 := min_le_left _ _
  have hε_le_ts : ε ≤ (t - s₀) / 2 := min_le_right _ _
  let K : Set ℝ := {s ∈ Set.Icc s₀ (t - ε) | h s ≤ 0}
  have hK_ne : K.Nonempty := ⟨s₀, ⟨le_rfl, by linarith⟩, le_of_lt hs₀_neg⟩
  have hK_bdd : BddAbove K := ⟨t - ε, fun s hs => hs.1.2⟩
  have hK_closed : IsClosed K := by
    have hsub : Set.Icc s₀ (t - ε) ⊆ Set.Icc (0 : ℝ) t := fun s hs =>
      ⟨hs₀.1.trans hs.1, by linarith [hs.2]⟩
    have hcontK : ContinuousOn h (Set.Icc s₀ (t - ε)) := hh_cont.mono hsub
    exact hcontK.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₁ : ℝ := sSup K
  have hs₁_mem : s₁ ∈ K := hK_closed.csSup_mem hK_ne hK_bdd
  have hs₁_Icc : s₁ ∈ Set.Icc (0 : ℝ) t := ⟨hs₀.1.trans hs₁_mem.1.1, by linarith [hs₁_mem.1.2]⟩
  have hs₁_lt_t : s₁ < t := by linarith [hs₁_mem.1.2]
  have hpos_right : ∀ s : ℝ, s₁ < s → s < t → 0 < h s := by
    intro s hs1 hs2
    by_cases hle : s ≤ t - ε
    · by_contra hle0
      push Not at hle0
      have hsK : s ∈ K := ⟨⟨hs₁_mem.1.1.trans (le_of_lt hs1), hle⟩, hle0⟩
      have := le_csSup hK_bdd hsK
      linarith
    · push Not at hle
      exact hpos_left s (by linarith) hs2
  have hs₁_nonneg : 0 ≤ h s₁ := by
    by_contra hneg
    push Not at hneg
    have hcont_at : ContinuousAt h s₁ := (hh_deriv s₁ hs₁_Icc).continuousAt
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨η, hη, hηball⟩ := hcont_at (-h s₁) (by linarith)
    let s := s₁ + min (η / 2) ((t - s₁) / 2)
    have hs_gt : s₁ < s := by
      have : 0 < min (η / 2) ((t - s₁) / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hs_lt : s < t := by
      have : min (η / 2) ((t - s₁) / 2) ≤ (t - s₁) / 2 := min_le_right _ _
      linarith
    have hdist : dist s s₁ < η := by
      have h1 : min (η / 2) ((t - s₁) / 2) ≤ η / 2 := min_le_left _ _
      have h2 : 0 < min (η / 2) ((t - s₁) / 2) := lt_min (by linarith) (by linarith)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hclose := hηball hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hpos := hpos_right s hs_gt hs_lt
    linarith
  have hs₁_zero : h s₁ = 0 := le_antisymm hs₁_mem.2 hs₁_nonneg
  have hfgs₁ : f s₁ = g s₁ := sub_eq_zero.mp hs₁_zero
  have hs₁_deriv_neg : b₁ s₁ (f s₁) - b₂ s₁ (g s₁) < 0 := by
    rw [hfgs₁]
    exact sub_neg.mpr (hb s₁ (g s₁))
  obtain ⟨δ₁, hδ₁, hneg_right⟩ :=
    exists_neg_right_of_hasDerivAt_neg (hh_deriv s₁ hs₁_Icc) hs₁_zero hs₁_deriv_neg
  let s₂ := s₁ + min (δ₁ / 2) ((t - s₁) / 2)
  have hs₂_gt : s₁ < s₂ := by
    have : 0 < min (δ₁ / 2) ((t - s₁) / 2) := lt_min (by linarith) (by linarith)
    linarith
  have hs₂_lt_t : s₂ < t := by
    have : min (δ₁ / 2) ((t - s₁) / 2) ≤ (t - s₁) / 2 := min_le_right _ _
    linarith
  have hs₂_lt_δ : s₂ < s₁ + δ₁ := by
    have : min (δ₁ / 2) ((t - s₁) / 2) ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have h1 := hpos_right s₂ hs₂_gt hs₂_lt_t
  have h2 := hneg_right s₂ hs₂_gt hs₂_lt_δ
  linarith
