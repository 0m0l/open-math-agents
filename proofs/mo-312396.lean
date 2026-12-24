import OMAStatements.S_mo_312396

open OMA.S_mo_312396 Polynomial Finset

theorem OMA.solution : type_of% @OMA.S_mo_312396.main := by
  classical
  intro G A V ι _ _ _ _ _ _ ρ j b w hw χ
  let mult := fun ψ : AddChar A ℂ => (univ.filter fun i => w i = ψ).card
  have trace (a : A) : χ a = ∑ i, w i a := by
    dsimp only [χ]
    rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    apply sum_congr rfl
    intro i _
    change LinearMap.toMatrix b b (ρ (j (Multiplicative.ofAdd a))) i i = w i a
    rw [LinearMap.toMatrix_apply, hw]
    simp
  have hmult : Fourier χ mult := by
    intro ψ
    simp_rw [trace, sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ i, if w i = ψ then (Fintype.card A : ℂ) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        change (∑ a, (w i - ψ) a) = _
        simp only [AddChar.sum_eq_ite, sub_eq_zero]
      _ = (mult ψ : ℂ) * Fintype.card A := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
  have unique (m : AddChar A ℂ → ℕ) (hm : Fourier χ m) : m = mult := by
    funext ψ
    have hc : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hc ((hm ψ).symm.trans (hmult ψ)))
  refine ⟨⟨mult, hmult, unique⟩, ?_⟩
  intro m hm R _ c
  rw [unique m hm]
  symm
  simpa only [prod_const, mult] using
    (prod_fiberwise' univ w (fun ψ => (1 + C (c ψ) * X : Polynomial R)))
