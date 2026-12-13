import OMAStatements.S_mo_351785

open Equiv OMA.S_mo_351785

theorem OMA.solution : type_of% @OMA.S_mo_351785.main := by
  have hs : ∀ {n : ℕ} (a b : Perm (Fin n)), sign (a * b) = sign a * sign b := by
    intro n a b
    simp [sign, Perm.sign_mul]
  have hsq : ∀ {n : ℕ} (a : Perm (Fin n)), sign a * sign a = 1 := by
    intro n a
    unfold sign
    rcases Int.units_eq_one_or (Perm.sign a) with h | h <;> simp [h]
  refine ⟨fun n r T τ => ?_, fun n r T hn hr => ?_⟩
  · unfold cayley
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.piCongrRight fun j => Equiv.mulLeft (τ j))
    intro σ
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_mulLeft, Perm.mul_apply, hs,
      Finset.prod_mul_distrib]
    have hP : (∏ j, sign (τ j)) * ∏ j, sign (τ j) = 1 := by
      rw [← Finset.prod_mul_distrib]
      simp [hsq]
    set P := ∏ j, sign (τ j)
    set A := ∏ j, sign (σ j)
    set B := ∏ i, T (fun j => τ j (σ j i))
    linear_combination (-(A * B)) * hP
  · unfold cayley
    let t : Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
    have ht : sign t = -1 := by
      unfold sign
      rw [Perm.sign_swap (by simp [Fin.ext_iff])]
      simp
    have hS : (∑ σ : Fin r → Perm (Fin n), (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i)) =
        -∑ σ : Fin r → Perm (Fin n), (∏ j, sign (σ j)) * ∏ i : Fin n, T (fun j => σ j i) := by
      rw [← Finset.sum_neg_distrib]
      apply Fintype.sum_equiv (Equiv.piCongrRight fun _ => Equiv.mulRight t)
      intro σ
      simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.coe_mulRight, Perm.mul_apply, hs,
        Finset.prod_mul_distrib, ht, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hr.neg_one_pow]
      rw [show (∏ i, T fun j => σ j (t i)) = ∏ i, T fun j => σ j i from
        Equiv.prod_comp t (fun i => T fun j => σ j i)]
      ring
    rw [div_eq_zero_iff]
    left
    linarith
