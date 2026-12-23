import OMAReductions.R_oeis_a356490_R1_H1_R2

-- Step oeis-a356490.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a356490.R1.H1.R2
-- Credit: Claude (claude-opus-5-5)

/-! For a symmetric integer matrix with odd diagonal and even off-diagonal entries, only the
identity and the transpositions contribute to the determinant modulo 8: every other permutation
moves at least three points, each contributing an even factor. A transposition (i j) contributes
-(A i j)^2 times an odd product, which is 4 mod 8 exactly when A i j is 2 mod 4. -/

namespace A356H1

open Matrix Finset

open Matrix Finset

theorem term_swap {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (i j : Fin m) (hij : i ≠ j) :
    (Equiv.Perm.sign (Equiv.swap i j) : ℤ) * ∏ k, A ((Equiv.swap i j) k) k =
      -(A j i * A i j * ∏ k ∈ (univ.erase i).erase j, A k k) := by
  rw [Equiv.Perm.sign_swap hij]
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  rw [← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have : ∏ k ∈ (univ.erase i).erase j, A ((Equiv.swap i j) k) k =
      ∏ k ∈ (univ.erase i).erase j, A k k := by
    apply Finset.prod_congr rfl
    intro k hk
    have h1 : k ≠ j := (mem_erase.mp hk).1
    have h2 : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
    rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
  rw [this]
  push_cast
  ring

/-- Every non-fixed point contributes an even factor. -/
theorem pow_two_dvd_term {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hoff : ∀ i j, i ≠ j → (2 : ℤ) ∣ A i j) (σ : Equiv.Perm (Fin m)) :
    (2 : ℤ) ^ σ.support.card ∣ ∏ k, A (σ k) k := by
  rw [← Finset.prod_mul_prod_compl σ.support]
  apply Dvd.dvd.mul_right
  rw [← Finset.prod_const]
  apply Finset.prod_dvd_prod_of_dvd
  intro k hk
  exact hoff _ _ (Equiv.Perm.mem_support.mp hk)

theorem swap_inj_pairs {m : ℕ} :
    Set.InjOn (fun p : Fin m × Fin m => Equiv.swap p.1 p.2)
      ((univ.filter (fun p : Fin m × Fin m => p.1 < p.2)) : Set (Fin m × Fin m)) := by
  rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hp hq
  simp only at h
  have h1 := congrArg (fun f => f a) h
  have h2 := congrArg (fun f => f c) h
  simp only [Equiv.swap_apply_left] at h1 h2
  rw [Equiv.swap_apply_def] at h1 h2
  rw [Fin.lt_def] at hp hq
  split_ifs at h1 h2 <;> simp only [Prod.mk.injEq] <;> subst_vars <;> simp_all [Fin.ext_iff] <;> omega

theorem swap_term_mod {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hsym : ∀ i j, A i j = A j i) (hoff : ∀ i j, i ≠ j → (2 : ℤ) ∣ A i j)
    (hdiag : ∀ i, Odd (A i i)) (i j : Fin m) (hij : i ≠ j) :
    (Equiv.Perm.sign (Equiv.swap i j) : ℤ) * ∏ k, A ((Equiv.swap i j) k) k ≡
      (if A i j % 4 = 2 then 4 else 0) [ZMOD 8] := by
  rw [term_swap A i j hij, hsym j i]
  have hQ : Odd (∏ k ∈ (univ.erase i).erase j, A k k) :=
    Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one (fun k _ => hdiag k)
  obtain ⟨c, hc⟩ := hQ
  obtain ⟨b, hb⟩ := hoff i j hij
  rw [hc, hb]
  rcases Int.even_or_odd b with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [if_neg (by omega)]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨(d + d) * (d + d) * (2 * c + 1) / 2, by
      rw [show (d + d) * (d + d) * (2 * c + 1) = 2 * (2 * d * d * (2 * c + 1)) by ring,
        Int.mul_ediv_cancel_left _ (by norm_num)]
      ring⟩
  · rw [if_pos (by omega)]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨(2 * d + 1) * (2 * d + 1) * c + 2 * d * d + 2 * d + 1, by ring⟩

theorem det_mod8 {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ)
    (hsym : ∀ i j, A i j = A j i) (hoff : ∀ i j, i ≠ j → (2 : ℤ) ∣ A i j)
    (hdiag : ∀ i, Odd (A i i)) :
    A.det % 8 = ((∏ i, A i i) + 4 * ((univ.filter (fun ij : Fin m × Fin m =>
      ij.1 < ij.2 ∧ A ij.1 ij.2 % 4 = 2)).card : ℤ)) % 8 := by
  classical
  let t : Equiv.Perm (Fin m) → ℤ := fun σ => (Equiv.Perm.sign σ : ℤ) * ∏ k, A (σ k) k
  let P := univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  let sw : Fin m × Fin m → Equiv.Perm (Fin m) := fun p => Equiv.swap p.1 p.2
  let S := insert (1 : Equiv.Perm (Fin m)) (P.image sw)
  have hdet : A.det = ∑ σ, t σ := Matrix.det_apply' A
  have hsplit : ∑ σ, t σ = ∑ σ ∈ univ \ S, t σ + ∑ σ ∈ S, t σ :=
    (Finset.sum_sdiff (subset_univ S)).symm
  -- the remaining permutations move at least three points
  have hrest : (8 : ℤ) ∣ ∑ σ ∈ univ \ S, t σ := by
    apply Finset.dvd_sum
    intro σ hσ
    have hnot : σ ∉ S := (mem_sdiff.mp hσ).2
    have hcard : 3 ≤ σ.support.card := by
      by_contra hlt
      rw [not_le] at hlt
      apply hnot
      rcases Nat.lt_or_ge σ.support.card 2 with h | h
      · have h0 : σ.support.card = 0 := by
          have := Equiv.Perm.card_support_ne_one (f := σ)
          omega
        rw [Equiv.Perm.card_support_eq_zero] at h0
        exact h0 ▸ mem_insert_self _ _
      · have h2 : σ.support.card = 2 := by omega
        obtain ⟨x, y, hxy, rfl⟩ := Equiv.Perm.card_support_eq_two.mp h2
        apply mem_insert_of_mem
        rcases lt_or_gt_of_ne hxy with hl | hl
        · exact mem_image.mpr ⟨(x, y), by simp [P, hl], rfl⟩
        · exact mem_image.mpr ⟨(y, x), by simp [P, hl], Equiv.swap_comm _ _⟩
    have h8 : (8 : ℤ) ∣ 2 ^ σ.support.card :=
      (show (8 : ℤ) ∣ 2 ^ 3 by norm_num).trans (pow_dvd_pow 2 hcard)
    exact Dvd.dvd.mul_left (h8.trans (pow_two_dvd_term A hoff σ)) _
  have h1notin : (1 : Equiv.Perm (Fin m)) ∉ P.image sw := by
    intro h
    obtain ⟨p, hp, hpe⟩ := mem_image.mp h
    have hne : p.1 ≠ p.2 := ne_of_lt (mem_filter.mp hp).2
    exact hne (Equiv.swap_eq_one_iff.mp hpe)
  have hS : ∑ σ ∈ S, t σ = (∏ i, A i i) + ∑ p ∈ P, t (sw p) := by
    rw [Finset.sum_insert h1notin, Finset.sum_image swap_inj_pairs]
    congr 1
    simp [t]
  have hswaps : ∑ p ∈ P, t (sw p) ≡ ∑ p ∈ P, (if A p.1 p.2 % 4 = 2 then (4 : ℤ) else 0)
      [ZMOD 8] := by
    apply Int.ModEq.sum
    intro p hp
    exact swap_term_mod A hsym hoff hdiag p.1 p.2 (ne_of_lt (mem_filter.mp hp).2)
  have hcount : ∑ p ∈ P, (if A p.1 p.2 % 4 = 2 then (4 : ℤ) else 0) =
      4 * ((univ.filter (fun ij : Fin m × Fin m =>
        ij.1 < ij.2 ∧ A ij.1 ij.2 % 4 = 2)).card : ℤ) := by
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, mul_comm]
  change A.det ≡ _ [ZMOD 8]
  rw [hdet, hsplit, hS, ← hcount]
  have h0 : ∑ σ ∈ univ \ S, t σ ≡ 0 [ZMOD 8] := (Int.modEq_zero_iff_dvd.mpr hrest)
  calc ∑ σ ∈ univ \ S, t σ + ((∏ i, A i i) + ∑ p ∈ P, t (sw p))
      ≡ 0 + ((∏ i, A i i) + ∑ p ∈ P, (if A p.1 p.2 % 4 = 2 then (4 : ℤ) else 0)) [ZMOD 8] :=
        h0.add (Int.ModEq.add_left _ hswaps)
    _ = _ := zero_add _

end A356H1

open OMA.S_oeis_a356490 Matrix

theorem OMA.solution : OMA.R_oeis_a356490_R1_H1_R2.H1 := by
  intro m
  dsimp only
  obtain ⟨hoff, hsym, hdiag, -, -, -⟩ := A356.parts_parity m
  exact A356H1.det_mod8 _ hsym hoff hdiag
