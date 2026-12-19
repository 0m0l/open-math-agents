import OMAStatements.S_arxiv_2304_13823
import Mathlib

open OMA.S_arxiv_2304_13823

private lemma twoRow {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℚ) (i s j : Fin k) (v w : ℚ)
    (hs : s ≠ i) (h : ∀ t, A i t = if t = i then v else if t = s then w else 0) :
    (A * B) i j = v * B i j + w * B s j := by
  rw [Matrix.mul_apply]
  have he t : A i t * B t j = (if t = i then v * B t j else 0) + (if t = s then w * B t j else 0) := by
    rw [h]; by_cases a : t = i <;> by_cases c : t = s <;> simp_all
  simp_rw [he]; simp [Finset.sum_add_distrib]

private lemma prevVal {n : ℕ} (x : Fin (n+2)) (hx : x ≠ 0) :
    (x - 1).val + 1 = x.val := by
  have hp : x.val ≠ 0 := fun h => hx (Fin.ext h)
  have hle : (1 : Fin (n+2)) ≤ x := by change (1 : Fin (n+2)).val ≤ x.val; rw [Fin.val_one]; omega
  rw [Fin.sub_val_of_le hle, Fin.val_one]; omega

private lemma chainProof {k : ℕ} (b : Fin k → ℚ) (hb : ∀ t, b t ≠ 0) : (Achain k b)⁻¹ = Mchain k b := by
  apply Matrix.inv_eq_right_inv
  ext i j
  let S := fun (i j : Fin k) => Finset.univ.filter (fun t => t < i ∨ j < t)
  have diag (a : Fin k) : S a a = Finset.univ.erase a := by ext t; simp [S, ← ne_iff_lt_or_gt]
  have hd : ∏ t, b t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun t _ => hb t)
  have diagonal : b i * Mchain k b i i = 1 := by
    change b i * (if i ≤ i then (-1 : ℚ)^(i.val-i.val) * (∏ t ∈ S i i, b t) / _ else 0) = 1
    simp [diag, ← mul_div_assoc, Finset.mul_prod_erase, hd]
  rw [Matrix.one_apply]
  by_cases hc : i.val+1 < k
  · let s : Fin k := ⟨i.val+1,hc⟩
    have hsi : s ≠ i := by intro h; have := congrArg Fin.val h; dsimp [s] at this; omega
    have row t : Achain k b i t = if t = i then b i else if t = s then 1 else 0 := by simp [Achain, Fin.ext_iff, s]
    rw [twoRow _ _ i s j _ _ hsi row, one_mul]
    by_cases he : i = j
    · subst j; have hle : ¬s ≤ i := by change ¬i.val+1 ≤ i.val; omega
      rw [diagonal]; simp [Mchain, hle]
    · rw [if_neg he]
      by_cases hl : i < j
      · have hij := hl.le
        have hs : s ≤ j := by change i.val+1 ≤ j.val; exact hl
        have hS : S s j = insert i (S i j) := by
          ext t; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; change (t.val < i.val+1 ∨ j.val < t.val) ↔ (t.val = i.val ∨ t.val < i.val ∨ j.val < t.val); omega
        have hn : i ∉ S i j := by simp [S, not_lt_of_ge hij]
        have hx : j.val-i.val = (j.val-s.val)+1 := by change j.val-i.val = j.val-(i.val+1)+1; change i.val < j.val at hl; omega
        change b i * (if i ≤ j then (-1 : ℚ)^_ * (∏ t ∈ S i j, b t) / _ else 0) + (if s ≤ j then (-1 : ℚ)^_ * (∏ t ∈ S s j, b t) / _ else 0) = 0
        grind
      · have ha : ¬i ≤ j := fun hh => he (le_antisymm hh (le_of_not_gt hl))
        have hs : ¬s ≤ j := fun hh => ha (le_trans (show i ≤ s from by change i.val ≤ i.val+1; omega) hh)
        simp [Mchain, ha, hs]
  · have row t : Achain k b i t = if t = i then b i else 0 := by
      have ht := t.isLt; simp [Achain, show t.val ≠ i.val+1 by omega]
    rw [Matrix.mul_apply]; simp_rw [row, ite_mul, zero_mul]; simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases h : i = j
    · subst j; simpa using diagonal
    · have hj := j.isLt; have hij : ¬i ≤ j := by change ¬i.val ≤ j.val; have := Fin.val_ne_of_ne h; omega
      simp [Mchain, hij, h]

private lemma loopProof (n : ℕ) (b : Fin (n+2) → ℚ)
    (hd : ∏ t, b t + (-1) ^ (n+2-1) ≠ 0) : (Aloop (n+2) b)⁻¹ = Mloop (n+2) b := by
  apply Matrix.inv_eq_right_inv
  ext i j
  have hone : (1 : Fin (n+2)) ≠ 0 := by intro h; have := congrArg Fin.val h; simp [Fin.val_one] at this
  have hs : i + 1 ≠ i := by simpa using hone
  rw [twoRow _ _ i (i+1) j (b i) 1 hs (fun _ => rfl), one_mul, Matrix.one_apply]
  let P := fun (m : ℕ) => ∏ t ∈ Finset.range m, b (j + 1 + Fin.ofNat (n+2) t)
  have step (m : ℕ) : P (m+1) = P m * b (j+1+Fin.ofNat (n+2) m) := by simp [P, Finset.prod_range_succ, Fin.ofNat_eq_cast]
  have full : P (n+2) = ∏ t, b t := by
    unfold P; rw [← Fin.prod_univ_eq_prod_range]; simpa [Fin.ofNat_eq_cast, add_assoc] using Equiv.prod_comp (Equiv.addLeft (j+1)) b
  have hm : (-1 : Fin (n+2)).val = n+1 := by rw [Fin.val_neg, Fin.val_one]; simp
  change b i * ((-1)^((j-i).val) * P (i-1-j).val / _) + ((-1)^((j-(i+1)).val) * P (i+1-1-j).val / _) = _
  by_cases h : i = j
  · subst i
    have he : j - 1 - j = -1 := by abel
    have hf : j - (j+1) = -1 := by abel
    have hg : j+1+Fin.ofNat (n+2) (n+1) = j := by
      have hv : Fin.ofNat (n+2) (-1 : Fin (n+2)).val = -1 := by apply Fin.ext; exact Nat.mod_eq_of_lt (Fin.isLt _)
      rw [hm] at hv; rw [hv]; simp
    have hh := step (n+1); rw [full, hg] at hh
    simp only [sub_self, Fin.val_zero, pow_zero, one_mul, he, hf, hm, add_sub_cancel_right, if_true, P, Finset.range_zero, Finset.prod_empty, mul_one] at *
    field_simp [hd] <;> rw [show n+2-1 = n+1 by omega, hh] <;> ring
  · have hi : i-j ≠ 0 := sub_ne_zero.mpr h
    have hj : j-i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have he : i-1-j = i-j-1 := by abel
    have hf : j-(i+1) = j-i-1 := by abel
    have hg : j+1+Fin.ofNat (n+2) (i-j-1).val = i := by simp_all
    have hh := step (i-j-1).val
    rw [prevVal _ hi, hg] at hh
    rw [he, hf, add_sub_cancel_right, hh, ← prevVal _ hj, pow_succ, if_neg h]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13823.main := by
  intro k inst hk b
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2, by omega⟩
  exact ⟨loopProof n b, chainProof b⟩
