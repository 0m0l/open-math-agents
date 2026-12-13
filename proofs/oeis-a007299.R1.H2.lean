import OMAReductions.R_oeis_a007299_R1
import Mathlib

open Matrix Finset
open scoped Matrix

theorem OMA.solution : OMA.R_oeis_a007299_R1.H2 := by
  intro k A signs gram
  let n : ℕ := 4 * k + 4
  let c : ℤ := 4 * (k : ℤ) + 4
  have hc_cast : (n : ℤ) = c := by simp [n, c]
  have hc_pos : 0 < c := by dsimp [c]; positivity
  -- Use the complementary Gram matrix as in `missing_row` of oeis-a007299.R1.
  let G := A.transpose * A
  let P : Matrix (Fin n) (Fin n) ℤ := c • 1 - G
  change A * A.transpose = c • 1 at gram
  have ag : A * G = c • A := by
    dsimp [G]
    rw [← Matrix.mul_assoc, gram, Matrix.smul_mul, Matrix.one_mul]
  have gg : G * G = c • G := by
    change (A.transpose * A) * G = c • (A.transpose * A)
    rw [Matrix.mul_assoc, ag, Matrix.mul_smul]
  have pp : P * P = c • P := by
    dsimp only [P]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul,
      Matrix.mul_one, gg, smul_sub]
    abel
  have ap : A * P = 0 := by
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ag, sub_self]
  have symmP (i j : Fin n) : P i j = P j i := by
    simp only [P, G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply]
    simp [mul_comm, eq_comm]
  have diag (i : Fin n) : P i i = 2 := by
    have sq (r : Fin (4 * k + 2)) : A r i * A r i = 1 := by
      rcases signs r i with h | h <;> norm_num [h]
    simp only [P, G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, if_true,
      Matrix.mul_apply, Matrix.transpose_apply, sq, smul_eq_mul, mul_one]
    simp [c]
  have evenP (i j : Fin n) : P i j ≡ 0 [ZMOD 2] := by
    by_cases h : i = j
    · subst j
      rw [diag]
      decide
    have hg : (∑ r, A r i * A r j) ≡ (∑ _r : Fin (4 * k + 2), (1 : ℤ)) [ZMOD 2] := by
      apply Int.ModEq.sum
      intro r _
      rcases signs r i with hi | hi <;> rcases signs r j with hj | hj <;> rw [hi, hj] <;> decide
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hg
    simp only [P, G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, if_neg h,
      smul_zero, zero_sub, Matrix.mul_apply, Matrix.transpose_apply]
    unfold Int.ModEq at hg ⊢
    push_cast at hg
    omega
  have dotP (i j : Fin n) : (∑ t, P t i * P t j) = c * P i j := by
    have h := congrFun (congrFun pp i) j
    change (∑ t, P i t * P t j) = c * P i j at h
    simpa only [fun t => symmP i t] using h
  have norm_add (i j : Fin n) (s : ℤ) (hs : s ^ 2 = 1) :
      (∑ t, (P t i + s * P t j) ^ 2) = c * (4 + 2 * s * P i j) := by
    calc
      _ = ∑ t, (P t i * P t i + 2 * s * (P t i * P t j) + P t j * P t j) := by
        apply sum_congr rfl
        intro t _
        linear_combination (P t j) ^ 2 * hs
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← mul_sum, dotP i i, dotP i j, dotP j j,
          diag i, diag j]
        ring
  have entries (i j : Fin n) : P i j = -2 ∨ P i j = 0 ∨ P i j = 2 := by
    have bound (s : ℤ) (hs : s ^ 2 = 1) : 0 ≤ 4 + 2 * s * P i j := by
      apply nonneg_of_mul_nonneg_right _ hc_pos
      rw [← norm_add i j s hs]
      exact sum_nonneg fun t _ => sq_nonneg _
    have hmin := bound 1 (by norm_num)
    have hmax := bound (-1) (by norm_num)
    have he := evenP i j
    unfold Int.ModEq at he
    omega
  let a : Fin n := ⟨0, by dsimp [n]; omega⟩
  have columnNorm (i : Fin n) : (∑ t, (P t i) ^ 2) = c * 2 := by
    simpa only [pow_two, diag] using dotP i i
  obtain ⟨b, hab⟩ : ∃ b, P a b = 0 := by
    by_contra! h
    have hsq (j : Fin n) : (P j a) ^ 2 = 4 := by
      have hne : P j a ≠ 0 := by simpa only [symmP j a] using h j
      rcases entries j a with he | he | he
      · norm_num [he]
      · exact (hne he).elim
      · norm_num [he]
    have hn := columnNorm a
    simp only [hsq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hc_cast] at hn
    omega
  -- Columns with inner product of absolute value 2c agree up to sign.
  have disjoint (j : Fin n) (hj : P j a ≠ 0) : P j b = 0 := by
    obtain ⟨s, hs, hzero⟩ : ∃ s : ℤ, s ^ 2 = 1 ∧ 4 + 2 * s * P j a = 0 := by
      rcases entries j a with he | he | he
      · exact ⟨1, by norm_num [he]⟩
      · exact (hj he).elim
      · exact ⟨-1, by norm_num [he]⟩
    have hz : (∑ t, (P t j + s * P t a) ^ 2) = 0 := by
      rw [norm_add j a s hs, hzero, mul_zero]
    have he := (sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg (P t j + s * P t a))).mp hz b
      (mem_univ b)
    rw [symmP b a, hab, mul_zero, add_zero] at he
    exact (symmP j b).trans (sq_eq_zero_iff.mp he)
  let u (j : Fin n) : ℤ := P j a + P j b
  have u_entries (j : Fin n) : u j = -2 ∨ u j = 0 ∨ u j = 2 := by
    by_cases hj : P j a = 0
    · simpa only [u, hj, zero_add] using entries j b
    · simpa only [u, disjoint j hj, add_zero] using entries j a
  -- The sum of the two columns has squared norm 4c and all coordinates have square at most 4.
  have norm_u : (∑ j, (u j) ^ 2) = c * 4 := by
    simpa [u, hab] using norm_add a b 1 (by norm_num)
  have defect (j : Fin n) : 0 ≤ 4 - (u j) ^ 2 := by
    rcases u_entries j with h | h | h <;> norm_num [h]
  have sum_defect : (∑ j, (4 - (u j) ^ 2)) = 0 := by
    rw [sum_sub_distrib, norm_u]
    simp [hc_cast]
  have u_sign (j : Fin n) : u j = -2 ∨ u j = 2 := by
    have hsq := (sum_eq_zero_iff_of_nonneg (fun j _ => defect j)).mp sum_defect j (mem_univ j)
    rcases u_entries j with h | h | h
    · exact Or.inl h
    · norm_num [h] at hsq
    · exact Or.inr h
  let v (j : Fin n) : ℤ := u j / 2
  have hv (j : Fin n) : (v j = 1 ∨ v j = -1) ∧ 2 * v j = u j := by
    rcases u_sign j with h | h <;> norm_num [v, h]
  have ap_entry (i : Fin (4 * k + 2)) (j : Fin n) : (∑ t, A i t * P t j) = 0 :=
    congrFun (congrFun ap i) j
  refine ⟨v, fun j => (hv j).1, fun i => ?_⟩
  apply mul_left_cancel₀ (a := (2 : ℤ)) (by norm_num)
  calc
    2 * (∑ j, A i j * v j) = ∑ j, A i j * (2 * v j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    _ = ∑ j, A i j * u j := by simp_rw [fun j => (hv j).2]
    _ = 2 * 0 := by simp [u, mul_add, sum_add_distrib, ap_entry]
