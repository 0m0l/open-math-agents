import OMAStatements.S_arxiv_2603_26921
import Mathlib

open OMA.S_arxiv_2603_26921

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26921.main := by
  intro C φ gCa gK gL VCa VK VL V₁ V₂ V₃ V₄ I _ hCa hK hL _ _
  let f V := gCa * gate V₁ V₂ V * (V - VCa) + gK * gate V₃ V₄ V * (V - VK) + gL * (V - VL)
  have hg a b V : 0 ≤ gate a b V := by unfold gate; linarith [Real.neg_one_lt_tanh ((V - a) / b)]
  have hgc a b : Continuous (gate a b) := by
    unfold gate; simp_rw [Real.tanh_eq_sinh_div_cosh]
    fun_prop (disch := intro x; exact (Real.cosh_pos _).ne')
  have hcont : Continuous f := by have := hgc V₁ V₂; have := hgc V₃ V₄; fun_prop
  let a := min (min VCa VK) (min VL (VL + I / gL))
  let b := max (max VCa VK) (max VL (VL + I / gL))
  have hI : gL * (VL + I / gL - VL) = I := by field_simp; ring
  have ha : f a ≤ I := by
    have : a ≤ VCa ∧ a ≤ VK ∧ a ≤ VL + I / gL :=
      ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    nlinarith [hg V₁ V₂ a, hg V₃ V₄ a, mul_nonneg hCa.le (hg V₁ V₂ a), mul_nonneg hK.le (hg V₃ V₄ a)]
  have hb : I ≤ f b := by
    have : VCa ≤ b ∧ VK ≤ b ∧ VL + I / gL ≤ b :=
      ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    nlinarith [hg V₁ V₂ b, hg V₃ V₄ b, mul_nonneg hCa.le (hg V₁ V₂ b), mul_nonneg hK.le (hg V₃ V₄ b)]
  obtain ⟨V, -, hV⟩ := intermediate_value_Icc
    (((min_le_left _ _).trans (min_le_left _ _)).trans ((le_max_left _ _).trans (le_max_left _ _)))
    hcont.continuousOn ⟨ha, hb⟩
  exact ⟨V, gate V₃ V₄ V,
    by unfold dV; exact div_eq_zero_iff.2 (Or.inl (by dsimp [f] at hV; linarith)), by simp [dN]⟩
