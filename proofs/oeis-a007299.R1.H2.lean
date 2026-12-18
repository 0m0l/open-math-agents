import OMAReductions.R_oeis_a007299_R1

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-astra)

/-! In a partial Hadamard matrix of order `n` with two missing rows, the complementary
Gram matrix `P = nI - AᵀA` has even entries, diagonal 2 and column squared norms `2n`.
Pick a zero entry in one column and subtract the column indexed by that entry.
Every coordinate of the difference is 2 modulo 4, and its squared norm is exactly
`4n`. Thus all its coordinates are ±2, and halving gives the required row. -/

open Finset Matrix

private lemma four_le_square {x : ℤ} (h : x ≤ -2 ∨ 2 ≤ x) : 4 ≤ x*x := by
  rcases h with h | h
  · nlinarith [sq_nonneg (x + 2)]
  · nlinarith [sq_nonneg (x - 2)]

private lemma sign_difference {x u v : ℤ}
    (hx : x = 1 ∨ x = -1) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) :
    x*u - x*v ≡ u-v [ZMOD 4] := by
  rcases hx with rfl | rfl <;> rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> decide

private lemma column_difference {n : ℕ} (hn : 0 < n) (P : Matrix (Fin n) (Fin n) ℤ)
    (symm : ∀ i j, P i j = P j i) (diag : ∀ i, P i i = 2)
    (parity : ∀ i j, P i j % 2 = 0)
    (dot : ∀ a b, ∑ i, P i a * P i b = (n : ℤ) * P a b)
    (diff : ∀ i a b, P i a - P i b ≡ P a a - P a b [ZMOD 4]) :
    ∃ a b, ∀ j, P j a - P j b = 2 ∨ P j a - P j b = -2 := by
  let a : Fin n := ⟨0, hn⟩
  have zero_entry : ∃ b, P a b = 0 := by
    by_contra! h
    have low (i : Fin n) : 4 ≤ P i a * P i a := by
      apply four_le_square
      have := parity i a
      have hne : P i a ≠ 0 := (symm i a).trans_ne (h i)
      omega
    have bound := sum_le_sum (s := univ) (fun i _ => low i)
    rw [dot, diag] at bound
    simp at bound
    omega
  obtain ⟨b, hb⟩ := zero_entry
  let w (i : Fin n) := P i a - P i b
  have lower (i : Fin n) : 0 ≤ w i * w i - 4 := by
    have h := diff i a b
    rw [diag, hb, sub_zero] at h
    change w i % 4 = 2 % 4 at h
    have := four_le_square (x := w i) (by omega)
    omega
  have norm : ∑ i, w i * w i = 4 * (n : ℤ) := by
    calc
      _ = ∑ i, (P i a * P i a + P i b * P i b - 2 * (P i a * P i b)) := by
        apply sum_congr rfl
        intro i _
        dsimp [w]
        ring
      _ = _ := by
        rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, dot, dot, dot, diag, diag, hb]
        ring
  have total : ∑ i, (w i * w i - 4) = 0 := by
    rw [sum_sub_distrib, norm]
    simp [mul_comm]
  refine ⟨a, b, fun i => ?_⟩
  have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => lower j)).mp total i (mem_univ i)
  have hz : (w i - 2) * (w i + 2) = 0 := by nlinarith
  change w i = 2 ∨ w i = -2
  rcases mul_eq_zero.mp hz with h | h <;> omega

theorem OMA.solution : OMA.R_oeis_a007299_R1.H2 := by
  intro k A signs gram
  let c : ℤ := 4 * (k : ℤ) + 4
  let G := A.transpose * A
  let P : Matrix (Fin (4*k+4)) (Fin (4*k+4)) ℤ := c • 1 - G
  have ag : A * G = c • A := by
    dsimp only [G]
    rw [← Matrix.mul_assoc, gram, Matrix.smul_mul, Matrix.one_mul]
  have gg : G * G = c • G := by
    change (A.transpose * A) * G = c • (A.transpose * A)
    rw [Matrix.mul_assoc, ag, Matrix.mul_smul]
  have pp : P * P = c • P := by
    dsimp only [P]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      gg, smul_sub]
    abel
  have ap : A * P = 0 := by
    dsimp only [P]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ag, sub_self]
  have symm (i j) : P i j = P j i := by
    simp only [P, G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    simp [eq_comm, mul_comm]
  have diag (i) : P i i = 2 := by
    have sq (r) : A r i * A r i = 1 := by rcases signs r i with h | h <;> rw [h] <;> norm_num
    simp only [P, G, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, if_true,
      Matrix.mul_apply, Matrix.transpose_apply, sq]
    simp [c]
  have dot (a b) : ∑ i, P i a * P i b = ((4*k+4 : ℕ) : ℤ) * P a b := by
    calc
      _ = ∑ i, P a i * P i b := sum_congr rfl (fun i _ => congrArg (· * P i b) (symm i a))
      _ = c * P a b := congrFun (congrFun pp a) b
      _ = _ := by simp [c]
  have entry (i j) : P i j ≡ -(G i j) [ZMOD 4] := by
    have hc : c ≡ 0 [ZMOD 4] := by dsimp [c, Int.ModEq]; omega
    change c * ((1 : Matrix _ _ ℤ) i j) - G i j ≡ -(G i j) [ZMOD 4]
    simpa using (hc.mul_right ((1 : Matrix _ _ ℤ) i j)).sub (Int.ModEq.refl (G i j))
  have parity (i j) : P i j % 2 = 0 := by
    have h : G i j ≡ ∑ _r : Fin (4*k+2), (1 : ℤ) [ZMOD 2] := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply]
      apply Int.ModEq.sum
      intro r _
      rcases signs r i with h | h <;> rcases signs r j with g | g <;> rw [h, g] <;> decide
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat] at h
    have h' := (entry i j).of_dvd (by decide : (2 : ℤ) ∣ 4)
    unfold Int.ModEq at h h'
    omega
  have diff (i a b) : P i a - P i b ≡ P a a - P a b [ZMOD 4] := by
    have g : G i a - G i b ≡ G a a - G a b [ZMOD 4] := by
      simp only [G, Matrix.mul_apply, Matrix.transpose_apply, ← sum_sub_distrib]
      apply Int.ModEq.sum
      intro r _
      exact (sign_difference (signs r i) (signs r a) (signs r b)).trans
        (sign_difference (signs r a) (signs r a) (signs r b)).symm
    have l := (entry i a).sub (entry i b)
    have r := (entry a a).sub (entry a b)
    unfold Int.ModEq at l r g ⊢
    omega
  obtain ⟨a, b, hab⟩ := column_difference (by omega) P symm diag parity dot diff
  let v (j) := (P j a - P j b) / 2
  refine ⟨v, fun j => ?_, fun i => ?_⟩
  · dsimp [v]
    rcases hab j with h | h <;> rw [h] <;> decide
  · have scale (j) : v j * 2 = P j a - P j b := by
      dsimp [v]
      rcases hab j with h | h <;> rw [h] <;> decide
    have eq : (∑ j, A i j * v j) * 2 = 0 := by
      rw [sum_mul]
      simp_rw [mul_assoc, scale, mul_sub]
      rw [sum_sub_distrib]
      change (A * P) i a - (A * P) i b = 0
      rw [ap]
      simp
    omega
