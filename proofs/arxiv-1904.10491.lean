import OMAStatements.S_arxiv_1904_10491
import Mathlib

open OMA.S_arxiv_1904_10491 Finset

namespace A1904

lemma sum_e {m j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ m) : ∑ t : Fin m, e (m := m) j t = 1 := by
  rw [Finset.sum_eq_single (⟨j - 1, by omega⟩ : Fin m)]
  · simp only [e]; rw [if_pos (show j - 1 + 1 = j by omega)]
  · intro b _ hb
    simp only [e]
    rw [if_neg]
    intro h
    apply hb
    ext; simp; omega
  · simp

lemma sum_e1_mul {m : ℕ} (hm : 0 < m) (g : Fin m → ℚ) :
    ∑ t : Fin m, e (m := m) 1 t * g t = g ⟨0, hm⟩ := by
  rw [Finset.sum_eq_single (⟨0, hm⟩ : Fin m)]
  · simp [e]
  · intro b _ hb
    simp only [e]
    rw [if_neg, zero_mul]
    intro h
    apply hb
    ext; simp; omega
  · simp

lemma S1 (m : ℕ) (i : ℕ) (hi : 1 ≤ i) :
    ∑ k ∈ Icc 1 (m - 1), (k : ℚ) * (if i = m - k then 1 else 0) =
      if i ≤ m - 1 then ((m - i : ℕ) : ℚ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (m - i)]
    · rw [if_pos (by omega), mul_one]
    · intro b hb hne
      simp only [mem_Icc] at hb
      rw [if_neg (by omega), mul_zero]
    · intro hn
      exfalso; apply hn; simp only [mem_Icc]; omega
  · apply Finset.sum_eq_zero
    intro b hb
    simp only [mem_Icc] at hb
    rw [if_neg (by omega), mul_zero]

lemma S2 (m : ℕ) (i : ℕ) (hi : i ≤ m) :
    ∑ k ∈ Icc 1 (m - 1), (k : ℚ) * (if i = m - k + 1 then 1 else 0) =
      if 2 ≤ i then ((m + 1 - i : ℕ) : ℚ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (m + 1 - i)]
    · rw [if_pos (by omega), mul_one]
    · intro b hb hne
      simp only [mem_Icc] at hb
      rw [if_neg (by omega), mul_zero]
    · intro hn
      exfalso; apply hn; simp only [mem_Icc]; omega
  · apply Finset.sum_eq_zero
    intro b hb
    simp only [mem_Icc] at hb
    rw [if_neg (by omega), mul_zero]

end A1904

open A1904

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10491.main := by
  intro m hm
  have hm0 : 0 < m := by omega
  have hmq : (m : ℚ) ≠ 0 := by positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [Lambda1, Finset.sum_sub_distrib, sum_e le_rfl (by omega : 1 ≤ m),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  · intro j hj
    simp only [mem_Icc] at hj
    have h1 : ∑ t : Fin m, alpha (m := m) j t = 0 := by
      simp only [alpha, Pi.sub_apply, Finset.sum_sub_distrib, sum_e (m := m) hj.1 (by omega),
        sum_e (m := m) (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ m), sub_self]
    simp only [dotProduct, Lambda1, sub_mul, Finset.sum_sub_distrib, sum_e1_mul hm0,
      ← Finset.mul_sum, h1, mul_zero, sub_zero]
    simp only [alpha, e, Pi.sub_apply]
    split_ifs <;> (try norm_num) <;> omega
  · funext t
    simp only [Lambda1, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, alpha, Pi.sub_apply, e,
      mul_sub, Finset.sum_sub_distrib]
    have ht := t.isLt
    rw [S1 m (t.val + 1) (by omega), S2 m (t.val + 1) (by omega)]
    rcases Nat.lt_or_ge t.val 1 with h | h
    · have c1 : t.val + 1 = 1 := by omega
      have c2 : t.val + 1 ≤ m - 1 := by omega
      have c3 : ¬ 2 ≤ t.val + 1 := by omega
      rw [if_pos c1, if_pos c2, if_neg c3, Nat.cast_sub (by omega)]
      push_cast
      rw [show (t.val : ℚ) = 0 by exact_mod_cast (show t.val = 0 by omega)]
      field_simp
      ring
    · have c1 : ¬ t.val + 1 = 1 := by omega
      have c3 : 2 ≤ t.val + 1 := by omega
      rw [if_neg c1, if_pos c3, Nat.cast_sub (by omega)]
      rcases Nat.lt_or_ge (t.val + 1) m with h' | h'
      · rw [if_pos (show t.val + 1 ≤ m - 1 by omega), Nat.cast_sub (by omega)]
        push_cast
        field_simp
        ring
      · rw [if_neg (show ¬ t.val + 1 ≤ m - 1 by omega)]
        have : (t.val : ℚ) + 1 = m := by exact_mod_cast (show t.val + 1 = m by omega)
        push_cast [Nat.cast_sub (show t.val ≤ m by omega)]
        field_simp
        linarith
