import OMAStatements.S_mo_303962

namespace OMA.S_mo_303962.Sol5

open WeierstrassCurve

variable {F : Type} [Field F]

theorem sing_facts (W : WeierstrassCurve F) {x y : F} (he : W.toAffine.Equation x y)
    (hn : ¬ W.toAffine.Nonsingular x y) :
    y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0 ∧
    W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0 ∧ 2 * y + W.a₁ * x + W.a₃ = 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff'] at hn
  rw [WeierstrassCurve.Affine.equation_iff'] at he
  push_neg at hn
  exact ⟨he, (hn (by rw [WeierstrassCurve.Affine.equation_iff']; exact he)).1,
    (hn (by rw [WeierstrassCurve.Affine.equation_iff']; exact he)).2⟩

theorem mk_sing (W : WeierstrassCurve F) (x y : F)
    (he : y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) = 0)
    (h1 : W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) = 0) (h2 : 2 * y + W.a₁ * x + W.a₃ = 0) :
    W.toAffine.Equation x y ∧ ¬ W.toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  refine ⟨he, ?_⟩
  rintro ⟨_, h | h⟩
  · exact h h1
  · exact h h2

theorem exists_sing [IsAlgClosed F] (W : WeierstrassCurve F) (hΔ : W.Δ = 0) :
    ∃ x y : F, W.toAffine.Equation x y ∧ ¬ W.toAffine.Nonsingular x y := by
  by_cases h2 : (2 : F) = 0
  · by_cases ha1 : W.a₁ = 0
    · have h3 : W.a₃ ^ 4 = 0 := by
        simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha1] at hΔ
        linear_combination hΔ + (8*W.a₂^3*W.a₃^2 + 32*W.a₂^3*W.a₆ - 8*W.a₂^2*W.a₄^2
          - 36*W.a₂*W.a₃^2*W.a₄ - 144*W.a₂*W.a₄*W.a₆ + 14*W.a₃^4 + 108*W.a₃^2*W.a₆
          + 32*W.a₄^3 + 216*W.a₆^2) * h2
      have ha3 : W.a₃ = 0 := pow_eq_zero_iff (by norm_num) |>.mp h3
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_eq_mul_self (-W.a₄)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_eq_mul_self
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
      refine ⟨x, y, mk_sing W x y ?_ ?_ ?_⟩
      · rw [ha1, ha3]; linear_combination -hy
      · rw [ha1]; linear_combination hx + (-x ^ 2 - W.a₂ * x) * h2
      · rw [ha1, ha3]; linear_combination y * h2
    · refine ⟨-W.a₃ / W.a₁, (3 * (-W.a₃ / W.a₁) ^ 2 + 2 * W.a₂ * (-W.a₃ / W.a₁) + W.a₄) / W.a₁,
        mk_sing W _ _ ?_ ?_ ?_⟩
      · have key : W.a₁ ^ 6 * (((3 * (-W.a₃ / W.a₁) ^ 2 + 2 * W.a₂ * (-W.a₃ / W.a₁) + W.a₄) / W.a₁) ^ 2
            + W.a₁ * (-W.a₃ / W.a₁) * ((3 * (-W.a₃ / W.a₁) ^ 2 + 2 * W.a₂ * (-W.a₃ / W.a₁) + W.a₄) / W.a₁)
            + W.a₃ * ((3 * (-W.a₃ / W.a₁) ^ 2 + 2 * W.a₂ * (-W.a₃ / W.a₁) + W.a₄) / W.a₁)
            - ((-W.a₃ / W.a₁) ^ 3 + W.a₂ * (-W.a₃ / W.a₁) ^ 2 + W.a₄ * (-W.a₃ / W.a₁) + W.a₆))
            = W.Δ - 2 * (-6*W.a₁^4*W.a₂*W.a₆ + 6*W.a₁^3*W.a₂*W.a₃*W.a₄ + 18*W.a₁^3*W.a₃*W.a₆
              - 6*W.a₁^2*W.a₂^2*W.a₃^2 - 24*W.a₁^2*W.a₂^2*W.a₆ + 4*W.a₁^2*W.a₂*W.a₄^2
              - 18*W.a₁^2*W.a₃^2*W.a₄ + 36*W.a₁^2*W.a₄*W.a₆ + 8*W.a₁*W.a₂^2*W.a₃*W.a₄
              + 24*W.a₁*W.a₂*W.a₃^3 + 72*W.a₁*W.a₂*W.a₃*W.a₆ - 48*W.a₁*W.a₃*W.a₄^2
              - 8*W.a₂^3*W.a₃^2 - 32*W.a₂^3*W.a₆ + 8*W.a₂^2*W.a₄^2 + 36*W.a₂*W.a₃^2*W.a₄
              + 144*W.a₂*W.a₄*W.a₆ - 18*W.a₃^4 - 108*W.a₃^2*W.a₆ - 32*W.a₄^3 - 216*W.a₆^2) := by
          simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈]
          field_simp
          ring
        rw [hΔ] at key
        simp only [h2, zero_mul, sub_zero, add_zero, zero_add] at key ⊢
        exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ ha1)
      · field_simp
        ring
      · rw [h2, zero_mul, zero_add]
        field_simp
        ring
  · have hP : W.twoTorsionPolynomial.a ≠ 0 := by
      simp only [WeierstrassCurve.twoTorsionPolynomial]
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id F) hP).mp
      (by rw [Polynomial.map_id]; exact IsAlgClosed.splits _)
    have hd := Cubic.discr_ne_zero_iff_roots_ne hP h3
    rw [WeierstrassCurve.twoTorsionPolynomial_discr, hΔ, mul_zero] at hd
    have hb := Cubic.b_eq_three_roots hP h3
    have hc := Cubic.c_eq_three_roots hP h3
    have hdd := Cubic.d_eq_three_roots hP h3
    simp only [RingHom.id_apply, WeierstrassCurve.twoTorsionPolynomial, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hb hc hdd
    have hr : ∃ r : F, 4 * r ^ 3 + (W.a₁ ^ 2 + 4 * W.a₂) * r ^ 2 + 2 * (2 * W.a₄ + W.a₁ * W.a₃) * r
        + (W.a₃ ^ 2 + 4 * W.a₆) = 0 ∧
        12 * r ^ 2 + 2 * (W.a₁ ^ 2 + 4 * W.a₂) * r + 2 * (2 * W.a₄ + W.a₁ * W.a₃) = 0 := by
      have : x = y ∨ x = z ∨ y = z := by tauto
      rcases this with h | h | h
      · subst h
        exact ⟨x, by linear_combination x ^ 2 * hb + x * hc + hdd,
          by linear_combination 2 * x * hb + hc⟩
      · subst h
        exact ⟨x, by linear_combination x ^ 2 * hb + x * hc + hdd,
          by linear_combination 2 * x * hb + hc⟩
      · subst h
        exact ⟨y, by linear_combination y ^ 2 * hb + y * hc + hdd,
          by linear_combination 2 * y * hb + hc⟩
    obtain ⟨r, hψ, hψ2⟩ := hr
    have h4 : (4 : F) ≠ 0 := by
      have : (4 : F) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    refine ⟨r, -(W.a₁ * r + W.a₃) / 2, mk_sing W _ _ ?_ ?_ ?_⟩
    · have hy : 2 * (-(W.a₁ * r + W.a₃) / 2) = -(W.a₁ * r + W.a₃) := by field_simp
      set y0 := -(W.a₁ * r + W.a₃) / 2
      have : (4 : F) * (y0 ^ 2 + W.a₁ * r * y0 + W.a₃ * y0 - (r ^ 3 + W.a₂ * r ^ 2 + W.a₄ * r + W.a₆))
          = 0 := by linear_combination (2 * y0 + W.a₁ * r + W.a₃) * hy - hψ
      exact (mul_eq_zero.mp this).resolve_left h4
    · have hy : 2 * (-(W.a₁ * r + W.a₃) / 2) = -(W.a₁ * r + W.a₃) := by field_simp
      set y0 := -(W.a₁ * r + W.a₃) / 2
      have : (4 : F) * (W.a₁ * y0 - (3 * r ^ 2 + 2 * W.a₂ * r + W.a₄)) = 0 := by
        linear_combination 2 * W.a₁ * hy - hψ2
      exact (mul_eq_zero.mp this).resolve_left h4
    · field_simp
      ring

end OMA.S_mo_303962.Sol5

open OMA.S_mo_303962.Sol5 in
theorem OMA.solution : type_of% @OMA.S_mo_303962.main := by
  intro F _ _ W
  have P2 : ∀ x y : F, W.toAffine.Equation x y → ¬ W.toAffine.Nonsingular x y →
      W.Δ = 0 ∧ W.c₄ = (W.a₁ ^ 2 + 4 * (3 * x + W.a₂)) ^ 2 := by
    intro x y he hn
    refine ⟨?_, ?_⟩
    · by_contra hΔ
      exact hn ((WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp he)
    · obtain ⟨_, h1, h2⟩ := sing_facts W he hn
      have h3' : W.a₃ = -(W.a₁ * x + 2 * y) := by linear_combination h2
      have h4' : W.a₄ = W.a₁ * y - 3 * x ^ 2 - 2 * W.a₂ * x := by linear_combination -h1
      simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
      rw [h4', h3']
      ring
  refine ⟨?_, P2, ?_, ?_⟩
  · intro x y he hn u v
    obtain ⟨h0, h1, h2⟩ := sing_facts W he hn
    rw [WeierstrassCurve.Affine.evalEval_polynomial]
    linear_combination h0 + u * h1 + v * h2
  · constructor
    · intro hall
      by_contra hcon
      push_neg at hcon
      obtain ⟨x, y, he, hn⟩ := exists_sing W hcon.1
      have hc := (P2 x y he hn).2
      rw [hcon.2] at hc
      exact hall x y he hn (pow_eq_zero_iff (by norm_num) |>.mp hc.symm)
    · intro h x y he hn hdisc
      obtain ⟨hΔ, hc⟩ := P2 x y he hn
      rcases h with h | h
      · exact h hΔ
      · apply h; rw [hc, hdisc]; ring
  · constructor
    · intro hall hΔ
      obtain ⟨x, y, he, hn⟩ := exists_sing W hΔ
      exact hn (hall x y he)
    · intro hΔ x y he
      exact (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp he
