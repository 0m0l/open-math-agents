import OMAStatements.S_mo_244240
import Mathlib

-- Problem: mo-244240
-- Upstream: https://mathoverflow.net/questions/244240
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux244240
open OMA.S_mo_244240

lemma key (E l a b c d : ℝ) (hE : E < 0) (hl : l ≠ 0) (hq : a ≠ 0 ∨ b ≠ 0)
    (h1 : (c ^ 2 + d ^ 2) / 2 - 1 / Real.sqrt (a ^ 2 + b ^ 2) = E)
    (h2 : a * d - b * c = l) :
    l ^ 4 / 4 ≤ a ^ 2 + b ^ 2 ∧
    |a| ≤ max (-1 / E) (2 / |l|) ∧ |b| ≤ max (-1 / E) (2 / |l|) ∧
    |c| ≤ max (-1 / E) (2 / |l|) ∧ |d| ≤ max (-1 / E) (2 / |l|) := by
  have hρ : 0 < a ^ 2 + b ^ 2 := by
    rcases hq with h | h
    · have := sq_pos_of_ne_zero h
      positivity
    · have := sq_pos_of_ne_zero h
      positivity
  set s := Real.sqrt (a ^ 2 + b ^ 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hρ
  have hss : s ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt hρ.le
  have h1' : c ^ 2 + d ^ 2 = 2 * E + 2 * (1 / s) := by linarith
  have hP : (c ^ 2 + d ^ 2) * s = 2 * E * s + 2 := by
    calc (c ^ 2 + d ^ 2) * s = (2 * E + 2 * (1 / s)) * s := by rw [h1']
      _ = 2 * E * s + 2 * (1 / s * s) := by ring
      _ = 2 * E * s + 2 := by rw [one_div_mul_cancel hs.ne', mul_one]
  have hCS : l ^ 2 ≤ s ^ 2 * (c ^ 2 + d ^ 2) := by
    rw [hss, ← h2]; nlinarith [sq_nonneg (a * c + b * d)]
  have h3 : s ^ 2 * (c ^ 2 + d ^ 2) = s * (2 * E * s + 2) := by rw [← hP]; ring
  have hl2 : l ^ 2 ≤ 2 * s := by nlinarith [mul_pos hs hs]
  have hPnn : 0 ≤ c ^ 2 + d ^ 2 := by positivity
  have hEs : -1 ≤ s * E := by nlinarith [mul_nonneg hPnn hs.le]
  have hPl : (c ^ 2 + d ^ 2) * l ^ 2 ≤ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hl2 hPnn]
  have hlabs : 0 < |l| := abs_pos.2 hl
  have hsE : s ≤ -1 / E := by rw [le_div_iff_of_neg hE]; linarith
  have hcd : ∀ x : ℝ, x ^ 2 ≤ c ^ 2 + d ^ 2 → |x| ≤ 2 / |l| := by
    intro x hx
    rw [le_div_iff₀ hlabs]
    have h0 : 0 ≤ |x| * |l| := by positivity
    have : (|x| * |l|) ^ 2 ≤ 4 := by
      rw [mul_pow, sq_abs, sq_abs]; nlinarith [sq_nonneg l]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hss]; nlinarith [sq_nonneg l]
  · exact le_max_of_le_left ((Real.abs_le_sqrt (by nlinarith [sq_nonneg b])).trans hsE)
  · exact le_max_of_le_left ((Real.abs_le_sqrt (by nlinarith [sq_nonneg a])).trans hsE)
  · exact le_max_of_le_right (hcd c (by nlinarith [sq_nonneg d]))
  · exact le_max_of_le_right (hcd d (by nlinarith [sq_nonneg c]))

lemma compact_of_neg (E l : ℝ) (hl : l ≠ 0) (hE : E < 0) : IsCompact (levelSet E l) := by
  set M := max (-1 / E) (2 / |l|)
  have hsub : levelSet E l ⊆ Set.Icc (-M, -M, -M, -M) (M, M, M, M) := by
    rintro ⟨a, b, c, d⟩ ⟨hq, h1, h2⟩
    obtain ⟨-, ha, hb, hc, hd⟩ := key E l a b c d hE hl hq h1 h2
    rw [abs_le] at ha hb hc hd
    simp only [Set.mem_Icc, Prod.le_def]
    exact ⟨⟨ha.1, hb.1, hc.1, hd.1⟩, ⟨ha.2, hb.2, hc.2, hd.2⟩⟩
  refine isCompact_Icc.of_isClosed_subset ?_ hsub
  have hl4 : 0 < l ^ 4 / 4 := by
    have := sq_pos_of_ne_zero hl
    positivity
  let C : Set (ℝ × ℝ × ℝ × ℝ) := {z | l ^ 4 / 4 ≤ z.1 ^ 2 + z.2.1 ^ 2}
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun z =>
    (z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - 1 / Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)
  let g : ℝ × ℝ × ℝ × ℝ → ℝ := fun z => z.1 * z.2.2.2 - z.2.1 * z.2.2.1
  have hC : IsClosed C := isClosed_le continuous_const (by fun_prop)
  have hf : ContinuousOn f C := by
    apply ContinuousOn.sub (by fun_prop)
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro z hz
    have : 0 < z.1 ^ 2 + z.2.1 ^ 2 := lt_of_lt_of_le hl4 hz
    exact (Real.sqrt_pos.2 this).ne'
  have hg : Continuous g := by fun_prop
  have heq : levelSet E l = (C ∩ f ⁻¹' {E}) ∩ g ⁻¹' {l} := by
    ext ⟨a, b, c, d⟩
    simp only [levelSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, C, f, g]
    constructor
    · rintro ⟨hq, h1, h2⟩
      exact ⟨⟨(key E l a b c d hE hl hq h1 h2).1, h1⟩, h2⟩
    · rintro ⟨⟨hC', h1⟩, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra h
      push Not at h
      rw [h.1, h.2] at hC'
      norm_num at hC'
      linarith
  rw [heq]
  exact (hf.preimage_isClosed_of_isClosed hC isClosed_singleton).inter
    (isClosed_singleton.preimage hg)

lemma neg_of_compact (E l : ℝ) (hK : IsCompact (levelSet E l)) : E < 0 := by
  by_contra hE
  push Not at hE
  obtain ⟨R, hR⟩ := (hK.image continuous_fst).bddAbove
  set r := max (max 1 (l ^ 2 / 2)) (R + 1) with hr_def
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrl : l ^ 2 / 2 ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  have hrR : R + 1 ≤ r := le_max_right _ _
  have hr : 0 < r := by linarith
  set X := 2 * E + 2 / r - l ^ 2 / r ^ 2 with hX_def
  have hlr : l ^ 2 / r ^ 2 ≤ 2 / r := by
    rw [div_le_div_iff₀ (by positivity) hr]; nlinarith
  have hX : 0 ≤ X := by
    have : 0 ≤ 2 * E := by linarith
    linarith
  have hmem : (r, (0 : ℝ), Real.sqrt X, l / r) ∈ levelSet E l := by
    refine ⟨Or.inl hr.ne', ?_, ?_⟩
    · simp only
      rw [Real.sq_sqrt hX]
      have : Real.sqrt (r ^ 2 + 0 ^ 2) = r := by
        rw [show r ^ 2 + (0:ℝ) ^ 2 = r ^ 2 by ring, Real.sqrt_sq hr.le]
      rw [this, hX_def]
      ring
    · simp only
      field_simp
      ring
  have := hR ⟨_, hmem, rfl⟩
  simp only at this
  linarith

end OMA.Aux244240

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := by
  intro E l hl
  exact ⟨OMA.Aux244240.neg_of_compact E l, OMA.Aux244240.compact_of_neg E l hl⟩
