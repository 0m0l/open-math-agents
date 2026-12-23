import OMAReductions.R_oeis_a356490_R1_H1_R2

-- Step oeis-a356490.R1.H1.R2.H2: hypothesis H2 of reduction oeis-a356490.R1.H1.R2
-- Credit: Claude (claude-opus-5-5)

/-! Let T be a symmetric integer matrix of even size m with even diagonal and odd off-diagonal
entries. Write T = (2E - 1) + J with J the all-ones matrix. Modulo 4, Y = 2E - 1 has inverse
-(1 + 2E) and det Y = 1 - 2 tr E. The matrix determinant lemma gives
det T = det Y * (1 - m - 2 * sum E). Symmetry makes sum E = tr E mod 2, so det T = 1 - m mod 4. -/

namespace A356H2

open Matrix Finset

theorem sum_symm_parity : ∀ (n : ℕ) (E : Matrix (Fin n) (Fin n) ℤ), (∀ i j, E i j = E j i) →
    ∃ k : ℤ, ∑ i, ∑ j, E i j = ∑ i, E i i + 2 * k := by
  intro n
  induction n with
  | zero => intro E _; exact ⟨0, by simp⟩
  | succ n ih =>
    intro E hE
    obtain ⟨k, hk⟩ := ih (fun i j => E i.succ j.succ) (fun i j => hE _ _)
    refine ⟨k + ∑ j : Fin n, E 0 j.succ, ?_⟩
    simp only [Fin.sum_univ_succ, Finset.sum_add_distrib]
    rw [hk]
    have : ∑ i : Fin n, E i.succ 0 = ∑ j : Fin n, E 0 j.succ :=
      Finset.sum_congr rfl (fun i _ => hE _ _)
    rw [this]
    ring

theorem key {m : ℕ} (hm : Even m) (T : Matrix (Fin m) (Fin m) ℤ)
    (hs : ∀ i j, T i j = T j i) (hd : ∀ i, Even (T i i))
    (ho : ∀ i j, i ≠ j → Odd (T i j)) :
    T.det ≡ 1 - (m : ℤ) [ZMOD 4] := by
  have hdiv : ∀ i j, (2 : ℤ) ∣ T i j - (if i = j then 0 else 1) := by
    intro i j
    by_cases h : i = j
    · subst h; simp only [if_true, sub_zero]; exact even_iff_two_dvd.mp (hd i)
    · simp only [h, if_false]
      obtain ⟨a, ha⟩ := ho i j h
      exact ⟨a, by rw [ha]; ring⟩
  let E : Matrix (Fin m) (Fin m) ℤ := fun i j => (T i j - (if i = j then 0 else 1)) / 2
  have hE : ∀ i j, T i j = 2 * E i j + (if i = j then 0 else 1) := by
    intro i j
    have := Int.mul_ediv_cancel' (hdiv i j)
    simp only [E]
    omega
  have hEs : ∀ i j, E i j = E j i := by
    intro i j
    simp only [E, hs i j, eq_comm (a := i)]
  obtain ⟨k, hk⟩ := sum_symm_parity m E hEs
  obtain ⟨r, hr⟩ := hm
  refine (ZMod.intCast_eq_intCast_iff _ _ 4).mp ?_
  rw [Int.cast_det]

  let Ez : Matrix (Fin m) (Fin m) (ZMod 4) := E.map (Int.cast)
  let Y : Matrix (Fin m) (Fin m) (ZMod 4) := -(1 + (-2 : ZMod 4) • Ez)
  let W : Matrix (Fin m) (Fin m) (ZMod 4) := -(1 + (2 : ZMod 4) • Ez)
  have h4 : (4 : ZMod 4) = 0 := rfl
  have hYW : Y * W = 1 := by
    simp only [Y, W]
    rw [neg_mul_neg]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have : ((2 : ZMod 4) * -2) = 0 := by decide
    rw [this, zero_smul, add_zero, neg_smul]
    abel
  let one : Fin m → ZMod 4 := fun _ => 1
  have hTz : (T.map (Int.cast : ℤ → ZMod 4)) =
      Y + replicateCol (Fin 1) one * replicateRow (Fin 1) one := by
    ext i j
    simp only [Matrix.map_apply, Y, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Ez, smul_eq_mul, one, Matrix.mul_apply, replicateCol_apply,
      replicateRow_apply, Finset.univ_unique, Finset.sum_singleton, mul_one]
    rw [hE i j]
    split_ifs <;> push_cast <;> ring
  have hfac : Y + replicateCol (Fin 1) one * replicateRow (Fin 1) one =
      Y * (1 + replicateCol (Fin 1) (W *ᵥ one) * replicateRow (Fin 1) one) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.replicateCol_mulVec,
      ← Matrix.mul_assoc, hYW, Matrix.one_mul]
  have hd1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (W *ᵥ one) one
  rw [hTz, hfac, det_mul]
  erw [hd1]
  have hdetY : Y.det = 1 - 2 * ∑ i, (E i i : ZMod 4) := by
    simp only [Y]
    rw [det_neg, det_one_add_smul]
    have hpow : ((-1 : ZMod 4)) ^ Fintype.card (Fin m) = 1 := by
      rw [Fintype.card_fin, hr]; exact Even.neg_one_pow ⟨r, rfl⟩
    rw [hpow]
    have : ((-2 : ZMod 4)) ^ 2 = 0 := by decide
    rw [this]
    simp [Matrix.trace, Ez]
    ring
  have hdot : one ⬝ᵥ (W *ᵥ one) = -(m : ZMod 4) - 2 * ∑ i, ∑ j, (E i j : ZMod 4) := by
    simp only [dotProduct, mulVec, one, W, one_mul, mul_one]
    simp [Matrix.neg_apply, Matrix.add_apply, Matrix.one_apply, Ez, Finset.sum_add_distrib,
      Finset.mul_sum]
    ring
  rw [hdetY, hdot]
  have hsum : (∑ i, ∑ j, (E i j : ZMod 4)) = ∑ i, (E i i : ZMod 4) + 2 * (k : ZMod 4) := by
    have := congrArg (Int.cast : ℤ → ZMod 4) hk
    push_cast at this
    exact this
  rw [hsum]
  generalize (∑ i, (E i i : ZMod 4)) = t
  have hm4 : ((m : ℤ) : ZMod 4) = 2 * (r : ZMod 4) := by rw [hr]; push_cast; ring
  have hm4' : (m : ZMod 4) = 2 * (r : ZMod 4) := by rw [hr]; push_cast; ring
  push_cast
  rw [hm4']
  linear_combination (-t - (k : ZMod 4) + (r : ZMod 4) * t + t ^ 2 + 2 * t * (k : ZMod 4)) * h4

theorem h2_of_key : OMA.R_oeis_a356490_R1_H1_R2.H2 := by
  intro k
  have hp := A356.parts_parity (2 * k)
  dsimp only at hp ⊢
  obtain ⟨_, _, _, hs, hd, ho⟩ := hp
  have := key (m := 2 * k) ⟨k, by ring⟩ _ hs hd ho
  exact this

end A356H2

theorem OMA.solution : OMA.R_oeis_a356490_R1_H1_R2.H2 := A356H2.h2_of_key
