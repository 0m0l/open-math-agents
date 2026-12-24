import OMAStatements.S_arxiv_1906_09863

open OMA.S_arxiv_1906_09863

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_09863.main := by
  intro p a I₁ I₂ hp ha hb hm
  have hmin : IsMinOn (fun t : ℝ => t ^ p * I₁ + (1 - t) ^ p * I₂)
      (Set.Icc 0 1) a := hm
  have hl := hmin.isLocalMin (Icc_mem_nhds ha hb)
  have h₁ : HasDerivAt (fun t : ℝ => t ^ p) (p * a ^ (p - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inr hp.le)
  have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) a :=
    (hasDerivAt_id a).const_sub 1
  have h₂ := hs.rpow_const (p := p) (Or.inr hp.le)
  have hd := hl.hasDerivAt_eq_zero ((h₁.mul_const I₁).add (h₂.mul_const I₂))
  have he : a ^ (p - 1) * I₁ = (1 - a) ^ (p - 1) * I₂ := by
    apply (mul_left_cancel₀ (show p ≠ 0 by linarith))
    linear_combination hd
  have hpa : a ^ p = a ^ (p - 1) * a := by
    conv_lhs => rw [show p = p - 1 + 1 by ring]
    exact Real.rpow_add_one ha.ne' _
  have hpb : (1 - a) ^ p = (1 - a) ^ (p - 1) * (1 - a) := by
    conv_lhs => rw [show p = p - 1 + 1 by ring]
    exact Real.rpow_add_one (sub_pos.mpr hb).ne' _
  have hv : a ^ p * I₁ + (1 - a) ^ p * I₂ = a ^ (p - 1) * I₁ := by
    rw [hpa, hpb]
    linear_combination (a - 1) * he
  exact ⟨he, hv, hv.trans he⟩
