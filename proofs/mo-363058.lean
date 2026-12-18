import OMAStatements.S_mo_363058
import Mathlib

/-!
`A * B ≠ B * A` is seen on the entry `(false, true)`.
For the eigenvector: the `i`-th summand of `L n x y` is `1` exactly when `x` vanishes off `i`
and `y` is `x` with bit `i` flipped, and `0` otherwise. Hence `(L v) x` is the sum over the
`i` with `x` vanishing off `i` of `v (flip_i x)`. For `x = dark` this is `n = r ^ 2`, for
`x = hot k` it is `v dark = r`, and for every other `x` it is `0`.
-/

open OMA.S_mo_363058 in
theorem OMA.solution : type_of% @OMA.S_mo_363058.main := by
  have hb1 : ∀ a b : Bool, a ≠ b → b ≠ !a → False := by decide
  have hb2 : ∀ a : Bool, a ≠ !a := by decide
  refine ⟨?_, ?_⟩
  · intro h
    have h2 := congrFun (congrFun h false) true
    simp [Matrix.mul_apply, A, B] at h2
  · intro n hn r hr
    have h0 : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hrne : r ≠ 0 := by
      rintro rfl
      apply h0
      rw [← hr]
      ring
    have hprod : ∀ (x y : Fin n → Bool) (i : Fin n),
        (∏ j, if j = i then B (x j) (y j) else A (x j) (y j)) =
        if (∀ j, j ≠ i → x j = false) then
          (if y = Function.update x i (!x i) then 1 else 0) else 0 := by
      intro x y i
      by_cases hx : ∀ j, j ≠ i → x j = false
      · rw [if_pos hx]
        by_cases hy : y = Function.update x i (!x i)
        · subst hy
          rw [if_pos rfl]
          apply Finset.prod_eq_one
          intro j _
          by_cases hj : j = i
          · subst hj
            rw [if_pos rfl, Function.update_self]
            simp only [B]
            exact if_pos (hb2 _)
          · rw [if_neg hj, Function.update_of_ne hj, hx j hj]
            simp [A]
        · rw [if_neg hy]
          obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          by_cases hji : j = i
          · subst hji
            rw [Function.update_self] at hj
            rw [if_pos rfl]
            simp only [B]
            exact if_neg (fun hne => hb1 _ _ hne hj)
          · rw [Function.update_of_ne hji, hx j hji] at hj
            rw [if_neg hji]
            simp only [A]
            exact if_neg (fun h => hj h.2)
      · rw [if_neg hx]
        obtain ⟨j, hj⟩ := not_forall.1 hx
        obtain ⟨hji, hxj⟩ := Classical.not_imp.1 hj
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [if_neg hji]
        simp only [A]
        exact if_neg (fun h => hxj h.1)
    have hinner : ∀ (x : Fin n → Bool) (i : Fin n),
        (∑ y, (∏ j, if j = i then B (x j) (y j) else A (x j) (y j)) * v r y) =
        if (∀ j, j ≠ i → x j = false) then v r (Function.update x i (!x i)) else 0 := by
      intro x i
      simp only [hprod]
      split_ifs <;> simp
    have hhot_ne : ∀ i : Fin n, hot i ≠ (dark : Fin n → Bool) := by
      intro i h
      have h3 := congrFun h i
      simp [hot, dark] at h3
    have hv_hot : ∀ i : Fin n, v r (hot i) = 1 := by
      intro i
      unfold v
      rw [if_neg (hhot_ne i), if_pos ⟨i, rfl⟩]
    have hv_dark : v r (dark : Fin n → Bool) = r := by
      unfold v
      rw [if_pos rfl]
    refine ⟨?_, ?_⟩
    · intro h
      have h2 := congrFun h dark
      rw [hv_dark] at h2
      exact hrne h2
    · funext x
      show (∑ y, L n x y * v r y) = r * v r x
      simp only [L, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [hinner]
      by_cases hxd : x = dark
      · subst hxd
        have hc : ∀ i : Fin n, Function.update (dark : Fin n → Bool) i (!dark i) = hot i := by
          intro i
          funext j
          by_cases hj : j = i
          · subst hj
            simp [dark, hot]
          · rw [Function.update_of_ne hj]
            simp [dark, hot, hj]
        have hs : ∀ i : Fin n, (if ∀ j, j ≠ i → (dark : Fin n → Bool) j = false then
            v r (Function.update (dark : Fin n → Bool) i (!dark i)) else 0) = 1 := by
          intro i
          have hd : ∀ j : Fin n, j ≠ i → (dark : Fin n → Bool) j = false := fun _ _ => rfl
          rw [if_pos hd, hc i, hv_hot i]
        rw [Finset.sum_congr rfl fun i _ => hs i, hv_dark, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← hr]
        ring
      · by_cases hxh : ∃ k, x = hot k
        · obtain ⟨k, rfl⟩ := hxh
          rw [hv_hot k, mul_one, Finset.sum_eq_single k]
          · have hcond : ∀ j, j ≠ k → hot k j = false := by
              intro j hj
              simp [hot, hj]
            have hupd : Function.update (hot k) k (!hot k k) = dark := by
              funext j
              by_cases hj : j = k
              · subst hj
                simp [hot, dark]
              · rw [Function.update_of_ne hj]
                simp [hot, dark, hj]
            rw [if_pos hcond, hupd, hv_dark]
          · intro b _ hb
            rw [if_neg]
            intro hcond'
            have h4 := hcond' k (Ne.symm hb)
            simp [hot] at h4
          · intro h
            exact absurd (Finset.mem_univ k) h
        · have hv0 : v r x = 0 := by
            unfold v
            rw [if_neg hxd, if_neg hxh]
          rw [hv0, mul_zero]
          apply Finset.sum_eq_zero
          intro i _
          rw [if_neg]
          intro hc
          cases hxi : x i
          · apply hxd
            funext j
            by_cases hj : j = i
            · rw [hj]
              exact hxi
            · exact hc j hj
          · apply hxh
            refine ⟨i, ?_⟩
            funext j
            by_cases hj : j = i
            · rw [hj, hxi]
              simp [hot]
            · rw [hc j hj]
              simp [hot, hj]
