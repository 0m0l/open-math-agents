import OMAStatements.S_mo_156757
import Mathlib
-- Credit: @pankajarm
open OMA.S_mo_156757
namespace OMA.S_mo_156757.Pf

theorem fwd {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X → E) (hf : Continuous f) (r : ℝ) (hr : 0 < r)
    (Z : Set X) (H : Realizes f r Z) :
      ∃ c : ℝ, 0 < c ∧ c < r ∧ ∃ h : X → E, Continuous h ∧
        (∀ x, h x = 0 ↔ x ∈ Z) ∧ ∀ x, c ≤ ‖f x‖ → h x = f x := by
  obtain ⟨g, hg, hZ, b, hb0, hbr, hgb⟩ := H
  set c1 := b + (r - b) / 3 with hc1
  set c := b + 2 * (r - b) / 3 with hc
  have hcc : 0 < c - c1 := by rw [hc, hc1]; linarith
  let φ : X → ℝ := fun x => max 0 (min 1 ((‖f x‖ - c1) / (c - c1)))
  have hφc : Continuous φ := by
    apply continuous_const.max
    apply continuous_const.min
    exact (hf.norm.sub continuous_const).div_const _
  let h : X → E := fun x => f x + (1 - φ x) • (g x - f x)
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => le_max_left _ _
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  refine ⟨c, by rw [hc]; linarith, by rw [hc]; linarith, h, ?_, ?_, ?_⟩
  · exact hf.add ((continuous_const.sub hφc).smul (hg.sub hf))
  · intro x
    rw [← hZ x]
    by_cases hx : ‖f x‖ ≤ c1
    · have : φ x = 0 := by
        apply le_antisymm _ (hφ0 x)
        apply max_le le_rfl
        apply le_trans (min_le_right _ _)
        apply div_nonpos_of_nonpos_of_nonneg (by linarith) hcc.le
      show f x + (1 - φ x) • (g x - f x) = 0 ↔ g x = 0
      rw [this, sub_zero, one_smul, add_sub_cancel]
    · push Not at hx
      have hgx := hgb x
      have hn1 : g x ≠ 0 := by
        intro h0
        rw [h0, zero_sub, norm_neg] at hgx
        linarith
      have hn2 : f x + (1 - φ x) • (g x - f x) ≠ 0 := by
        intro h0
        have e1 : ‖(1 - φ x) • (g x - f x)‖ ≤ b := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hφ1 x])]
          have := hφ0 x
          nlinarith [norm_nonneg (g x - f x)]
        have e2 : f x = -((1 - φ x) • (g x - f x)) := eq_neg_of_add_eq_zero_left h0
        rw [e2, norm_neg] at hx
        linarith
      exact ⟨fun h0 => absurd h0 hn2, fun h0 => absurd h0 hn1⟩
  · intro x hx
    have : φ x = 1 := by
      apply le_antisymm (hφ1 x)
      apply le_trans _ (le_max_right _ _)
      apply le_min le_rfl
      rw [le_div_iff₀ hcc]
      linarith
    show f x + (1 - φ x) • (g x - f x) = f x
    rw [this, sub_self, zero_smul, add_zero]

theorem bwd {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : X → E) (hf : Continuous f) (r : ℝ) (hr : 0 < r)
    (Z : Set X) (H : ∃ c : ℝ, 0 < c ∧ c < r ∧ ∃ h : X → E, Continuous h ∧
        (∀ x, h x = 0 ↔ x ∈ Z) ∧ ∀ x, c ≤ ‖f x‖ → h x = f x) : Realizes f r Z := by
  obtain ⟨c, hc0, hcr, h, hh, hZ, hfh⟩ := H
  set b := (c + r) / 2 with hb
  have hb0 : 0 < b := by rw [hb]; linarith
  let T : E → E := fun v => (b / max b ‖v‖) • v
  have hmax : ∀ v : E, 0 < max b ‖v‖ := fun v => lt_of_lt_of_le hb0 (le_max_left _ _)
  have hTc : Continuous T := by
    apply Continuous.smul _ continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm) (fun v => (hmax v).ne')
  have hTn : ∀ v : E, ‖T v‖ ≤ b := by
    intro v
    show ‖(b / max b ‖v‖) • v‖ ≤ b
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb0.le (hmax v).le),
      div_mul_eq_mul_div, div_le_iff₀ (hmax v)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hb0.le
  have hTid : ∀ v : E, ‖v‖ ≤ b → T v = v := by
    intro v hv
    show (b / max b ‖v‖) • v = v
    rw [max_eq_left hv, div_self hb0.ne', one_smul]
  have hTbig : ∀ v : E, b < ‖v‖ → ‖T v‖ = b := by
    intro v hv
    show ‖(b / max b ‖v‖) • v‖ = b
    rw [max_eq_right hv.le, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hb0.le (by linarith)), div_mul_cancel₀]
    linarith
  refine ⟨fun x => f x + T (h x - f x), hf.add (hTc.comp (hh.sub hf)), ?_, b, hb0.le,
    by rw [hb]; linarith, ?_⟩
  · intro x
    rw [← hZ x]
    by_cases hx : ‖h x - f x‖ ≤ b
    · show f x + T (h x - f x) = 0 ↔ h x = 0
      rw [hTid _ hx, add_sub_cancel]
    · push Not at hx
      have hfx : ‖f x‖ < c := by
        by_contra hc
        push Not at hc
        rw [hfh x hc, sub_self, norm_zero] at hx
        linarith
      have hn1 : h x ≠ 0 := by
        intro h0
        rw [h0, zero_sub, norm_neg] at hx
        linarith
      have hn2 : f x + T (h x - f x) ≠ 0 := by
        intro h0
        have e2 : T (h x - f x) = -f x := eq_neg_of_add_eq_zero_right h0
        have := hTbig _ hx
        rw [e2, norm_neg] at this
        linarith
      exact ⟨fun h0 => absurd h0 hn2, fun h0 => absurd h0 hn1⟩
  · intro x
    show ‖f x + T (h x - f x) - f x‖ ≤ b
    rw [add_sub_cancel_left]
    exact hTn _

end OMA.S_mo_156757.Pf

theorem OMA.solution : type_of% @OMA.S_mo_156757.main := by
  intro X E _ _ _ f hf r hr Z
  exact ⟨OMA.S_mo_156757.Pf.fwd f hf r hr Z, OMA.S_mo_156757.Pf.bwd f hf r hr Z⟩
