import OMAStatements.S_mo_264796
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_264796 MeasureTheory

namespace OMA.P_mo_264796

private lemma negPartSq_nonneg (s : ℝ) : 0 ≤ negPartSq s := by
  unfold negPartSq
  split_ifs
  · positivity
  · exact le_rfl

private lemma negPartSq_eq_zero_iff (s : ℝ) : negPartSq s = 0 ↔ 0 ≤ s := by
  unfold negPartSq
  by_cases hs : s ≤ 0
  · simp only [if_pos hs]
    constructor
    · intro h
      have hsq : s ^ 2 = 0 := by linarith
      have hs0 : s = 0 := sq_eq_zero_iff.mp hsq
      linarith
    · intro h
      have hs0 : s = 0 := le_antisymm hs h
      rw [hs0]; norm_num
  · simp only [if_neg hs, true_iff]
    linarith

private lemma hasDerivAt_negPartSq (s : ℝ) :
    HasDerivAt negPartSq (if s ≤ 0 then s else 0) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hle : s ≤ 0 := le_of_lt hs
    rw [if_pos hle]
    have hsq : HasDerivAt (fun r : ℝ => r ^ 2 / 2) s s := by
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / 2) (((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2) s :=
        (hasDerivAt_pow 2 s).div_const 2
      have heq : ((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2 = s := by norm_num
      rwa [heq] at h1
    refine hsq.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hs] with r hr
    simp [negPartSq, le_of_lt hr]
  · simp only [le_refl, ↓reduceIte]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, ‖t⁻¹ • (negPartSq (0 + t) - negPartSq 0)‖ ≤ |t| / 2 := by
      intro t
      rw [zero_add, show negPartSq 0 = 0 by simp [negPartSq], sub_zero, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv]
      by_cases ht : t ≤ 0
      · simp only [negPartSq, if_pos ht]
        have habs : |t ^ 2 / 2| = |t| ^ 2 / 2 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg t), sq_abs]
        rw [habs]
        by_cases ht0 : t = 0
        · subst ht0; simp
        · have hne : |t| ≠ 0 := abs_ne_zero.mpr ht0
          have heq : |t|⁻¹ * (|t| ^ 2 / 2) = |t| / 2 := by field_simp [hne]
          linarith
      · simp only [negPartSq, if_neg ht, abs_zero, mul_zero]
        positivity
    have htend : Filter.Tendsto (fun t : ℝ => |t| / 2) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => |t| / 2) (nhds 0) (nhds (|(0 : ℝ)| / 2)) :=
        (continuous_abs.div_const 2).continuousAt.tendsto
      simpa using h1.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm (fun t => hbound t) htend
  · have hnle : ¬ (s ≤ 0) := not_le.mpr hs
    rw [if_neg hnle]
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds hs] with r hr
    simp [negPartSq, not_le.mpr hr]

private lemma continuous_negPartSq : Continuous negPartSq :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_negPartSq s).continuousAt

end OMA.P_mo_264796

theorem OMA.solution : type_of% @OMA.S_mo_264796.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro X lam φ t x
    have hterm_nn : ∀ i : ℕ, 0 ≤ Real.exp (-lam i * t) * φ i x * φ i x := by
      intro i
      have heq : Real.exp (-lam i * t) * φ i x * φ i x = Real.exp (-lam i * t) * (φ i x) ^ 2 := by
        ring
      rw [heq]
      exact mul_nonneg (le_of_lt (Real.exp_pos _)) (sq_nonneg _)
    refine ⟨tsum_nonneg hterm_nn, ?_⟩
    intro hsum ⟨i₀, hi₀⟩
    have hpos : 0 < Real.exp (-lam i₀ * t) * φ i₀ x * φ i₀ x := by
      have heq : Real.exp (-lam i₀ * t) * φ i₀ x * φ i₀ x =
          Real.exp (-lam i₀ * t) * (φ i₀ x) ^ 2 := by ring
      rw [heq]
      exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi₀)
    have hle : Real.exp (-lam i₀ * t) * φ i₀ x * φ i₀ x ≤ heatKernel lam φ t x x :=
      hsum.le_tsum i₀ (fun j _ => hterm_nn j)
    linarith
  · intro s
    exact ⟨OMA.P_mo_264796.negPartSq_nonneg s,
      OMA.P_mo_264796.negPartSq_eq_zero_iff s,
      OMA.P_mo_264796.hasDerivAt_negPartSq s⟩
  · intro L T u D hL hT hucont hu0 hDnn hEderiv t ht x hx
    let E : ℝ → ℝ := fun s => ∫ y in (0 : ℝ)..L, negPartSq (u s y)
    have hE0 : E 0 = 0 := by
      have h0 : ∀ y ∈ Set.uIcc (0 : ℝ) L, negPartSq (u 0 y) = 0 := by
        intro y hy
        rw [Set.uIcc_of_le (le_of_lt hL)] at hy
        exact (OMA.P_mo_264796.negPartSq_eq_zero_iff _).mpr (hu0 y hy)
      change ∫ y in (0 : ℝ)..L, negPartSq (u 0 y) = 0
      rw [intervalIntegral.integral_congr h0]
      simp
    have hEt_le : E t ≤ 0 := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · linarith
      · have hcont : ContinuousOn E (Set.Icc 0 t) := fun s hs =>
          (hEderiv s ⟨hs.1, le_trans hs.2 ht.2⟩).continuousAt.continuousWithinAt
        have hd : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt E (-D s) s := fun s hs =>
          hEderiv s ⟨le_of_lt hs.1, le_trans (le_of_lt hs.2) ht.2⟩
        obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope E (fun s => -D s) ht_pos hcont hd
        have hDξ : 0 ≤ D ξ := hDnn ξ ⟨le_of_lt hξ.1, le_trans (le_of_lt hξ.2) ht.2⟩
        have hdiv : (E t - E 0) / (t - 0) ≤ 0 := by linarith
        have := (div_le_iff₀ (sub_pos.mpr ht_pos)).mp hdiv
        linarith
    have hEt_nn : 0 ≤ E t :=
      intervalIntegral.integral_nonneg (le_of_lt hL) fun y _ => OMA.P_mo_264796.negPartSq_nonneg _
    have hEt0 : ∫ y in (0 : ℝ)..L, negPartSq (u t y) = 0 := le_antisymm hEt_le hEt_nn
    have hcont_t : ContinuousOn (fun y => negPartSq (u t y)) (Set.Icc 0 L) :=
      OMA.P_mo_264796.continuous_negPartSq.comp_continuousOn (hucont t ht)
    have hzero_x : negPartSq (u t x) = 0 := by
      by_contra hne
      have hpos : 0 < negPartSq (u t x) :=
        lt_of_le_of_ne (OMA.P_mo_264796.negPartSq_nonneg _) (Ne.symm hne)
      have hint_pos : 0 < ∫ y in (0 : ℝ)..L, negPartSq (u t y) :=
        intervalIntegral.integral_pos hL hcont_t
          (fun y _ => OMA.P_mo_264796.negPartSq_nonneg _) ⟨x, hx, hpos⟩
      linarith
    exact (OMA.P_mo_264796.negPartSq_eq_zero_iff _).mp hzero_x
