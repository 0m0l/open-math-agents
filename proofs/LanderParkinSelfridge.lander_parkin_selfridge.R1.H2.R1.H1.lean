import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

-- Step LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1.H1
-- Remove all prime factors common to every term by strong induction on the sum
-- of the left-hand terms, and put the shorter side on the left.

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro hprimitive
  have sorted : ∀ (s k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
      (∑ i, x i) = s → 5 ≤ k → 0 < n → n ≤ m → n + m < k →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
      ∑ i, x i ^ k = ∑ j, y j ^ k → False := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro k n m x y hs hk hn hnm hbound hx hy hxy heq
      by_cases hfree : ∀ p : ℕ, p.Prime →
          (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)
      · exact hprimitive k n m x y hk hn hnm hbound hx hy hxy hfree heq
      · push_neg at hfree
        obtain ⟨p, hp, hpx, hpy⟩ := hfree
        let u : Fin n → ℕ := fun i => x i / p
        let v : Fin m → ℕ := fun j => y j / p
        have hux (i : Fin n) : p * u i = x i := Nat.mul_div_cancel' (hpx i)
        have hvy (j : Fin m) : p * v j = y j := Nat.mul_div_cancel' (hpy j)
        have hu (i : Fin n) : 0 < u i :=
          Nat.div_pos (Nat.le_of_dvd (hx i) (hpx i)) hp.pos
        have hv (j : Fin m) : 0 < v j :=
          Nat.div_pos (Nat.le_of_dvd (hy j) (hpy j)) hp.pos
        have huv : ∀ i j, u i ≠ v j := by
          intro i j hij
          apply hxy i j
          rw [← hux i, ← hvy j, hij]
        letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        have hupos : 0 < ∑ i, u i :=
          Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
        have hsum : p * (∑ i, u i) = ∑ i, x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => hux i)
        have hslt : (∑ i, u i) < s := by
          rw [← hs, ← hsum]
          exact lt_mul_of_one_lt_left hupos hp.one_lt
        have heq' : ∑ i, u i ^ k = ∑ j, v j ^ k := by
          apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
          calc
            p ^ k * (∑ i, u i ^ k) = ∑ i, p ^ k * u i ^ k := Finset.mul_sum _ _ _
            _ = ∑ i, x i ^ k := by
              apply Finset.sum_congr rfl
              intro i _
              rw [← hux i, mul_pow]
            _ = ∑ j, y j ^ k := heq
            _ = ∑ j, p ^ k * v j ^ k := by
              apply Finset.sum_congr rfl
              intro j _
              rw [← hvy j, mul_pow]
            _ = p ^ k * (∑ j, v j ^ k) := (Finset.mul_sum _ _ _).symm
        exact ih (∑ i, u i) hslt k n m u v rfl hk hn hnm hbound hu hv huv heq'
  intro k n m x y hk hn hm hx hy hxy heq
  by_contra! hbound
  by_cases hnm : n ≤ m
  · exact sorted (∑ i, x i) k n m x y rfl hk hn hnm hbound hx hy hxy heq
  · exact sorted (∑ j, y j) k m n y x rfl hk hm (by omega) (by omega)
      hy hx (fun i j => (hxy j i).symm) heq.symm
