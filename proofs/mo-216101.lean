import OMAStatements.S_mo_216101
import Mathlib

-- Credit: @pankajarm

namespace X213w1A

lemma sqrt_key (a b c d : ℝ) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (c ^ 2 + d ^ 2) + |a - c| + |b - d| := by
  set v := Real.sqrt (c ^ 2 + d ^ 2) with hv
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hv2 : v ^ 2 = c ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have hc : |c| ≤ v := Real.abs_le_sqrt (by nlinarith [sq_nonneg d])
  have hd : |d| ≤ v := Real.abs_le_sqrt (by nlinarith [sq_nonneg c])
  have ha : |a| ≤ |c| + |a - c| := by
    have := abs_add_le c (a - c); simp at this; linarith
  have hb : |b| ≤ |d| + |b - d| := by
    have := abs_add_le d (b - d); simp at this; linarith
  have hp := abs_nonneg (a - c)
  have hq := abs_nonneg (b - d)
  have ha2 : a ^ 2 ≤ (|c| + |a - c|) ^ 2 := by
    rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb2 : b ^ 2 ≤ (|d| + |b - d|) ^ 2 := by
    rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e1 : |c| ^ 2 = c ^ 2 := sq_abs c
  have e2 : |d| ^ 2 = d ^ 2 := sq_abs d
  nlinarith [mul_le_mul_of_nonneg_right hc hp, mul_le_mul_of_nonneg_right hd hq,
    mul_nonneg hp hq, mul_nonneg hv0 hp, mul_nonneg hv0 hq]

lemma abs_key (a b c d : ℝ) :
    |Real.sqrt (a ^ 2 + b ^ 2) - Real.sqrt (c ^ 2 + d ^ 2)| ≤ |a - c| + |b - d| := by
  rw [abs_le]
  have h1 := sqrt_key a b c d
  have h2 := sqrt_key c d a b
  rw [abs_sub_comm c a, abs_sub_comm d b] at h2
  constructor <;> linarith

lemma edist_key (a b c d : ℝ) :
    edist (Real.sqrt (a ^ 2 + b ^ 2)) (Real.sqrt (c ^ 2 + d ^ 2)) ≤ edist a c + edist b d := by
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_key a b c d)

lemma evar_le (s : Set ℝ) (σ₁ σ₂ : ℝ → ℝ) :
    eVariationOn (fun x => Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2)) s ≤
      eVariationOn σ₁ s + eVariationOn σ₂ s := by
  unfold eVariationOn
  refine iSup_le fun p => ?_
  calc (∑ i ∈ Finset.range p.1, edist (Real.sqrt (σ₁ (p.2.1 (i + 1)) ^ 2 + σ₂ (p.2.1 (i + 1)) ^ 2))
          (Real.sqrt (σ₁ (p.2.1 i) ^ 2 + σ₂ (p.2.1 i) ^ 2)))
      ≤ ∑ i ∈ Finset.range p.1, (edist (σ₁ (p.2.1 (i + 1))) (σ₁ (p.2.1 i)) +
          edist (σ₂ (p.2.1 (i + 1))) (σ₂ (p.2.1 i))) :=
        Finset.sum_le_sum fun i _ => edist_key _ _ _ _
    _ = (∑ i ∈ Finset.range p.1, edist (σ₁ (p.2.1 (i + 1))) (σ₁ (p.2.1 i))) +
          ∑ i ∈ Finset.range p.1, edist (σ₂ (p.2.1 (i + 1))) (σ₂ (p.2.1 i)) :=
        Finset.sum_add_distrib
    _ ≤ _ := add_le_add (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } =>
          ∑ i ∈ Finset.range p.1, edist (σ₁ (p.2.1 (i + 1))) (σ₁ (p.2.1 i))) p)
        (le_iSup (fun p : ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s } =>
          ∑ i ∈ Finset.range p.1, edist (σ₂ (p.2.1 (i + 1))) (σ₂ (p.2.1 i))) p)

end X213w1A

theorem OMA.solution : type_of% @OMA.S_mo_216101.main := by
  intro c₁ c₂ s σ₁ σ₂ hc h1 h2 hb1 hb2 σ
  have pos : ∀ x, 0 < σ₁ x ^ 2 + σ₂ x ^ 2 := fun x => by
    have : 0 < σ₁ x := lt_of_lt_of_le hc (h1 x).1
    positivity
  refine ⟨fun x => ⟨?_, ?_⟩, ?_, fun x => ?_⟩
  · show Real.sqrt 2 * c₁ ≤ Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2)
    rw [show Real.sqrt 2 * c₁ = Real.sqrt (2 * c₁ ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc.le]]
    apply Real.sqrt_le_sqrt
    obtain ⟨a1, _⟩ := h1 x; obtain ⟨a2, _⟩ := h2 x
    nlinarith
  · show Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2) ≤ Real.sqrt 2 * c₂
    obtain ⟨a1, b1⟩ := h1 x; obtain ⟨a2, b2⟩ := h2 x
    have hc2 : 0 ≤ c₂ := by linarith
    rw [show Real.sqrt 2 * c₂ = Real.sqrt (2 * c₂ ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hc2]]
    apply Real.sqrt_le_sqrt
    nlinarith
  · unfold BoundedVariationOn at *
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hb1, hb2⟩) (X213w1A.evar_le s σ₁ σ₂)
  · show (σ₁ x / Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2)) ^ 2 +
      (σ₂ x / Real.sqrt (σ₁ x ^ 2 + σ₂ x ^ 2)) ^ 2 = 1
    rw [div_pow, div_pow, Real.sq_sqrt (pos x).le, ← add_div, div_self (pos x).ne']
