import OMAStatements.S_oeis_a141387
import Mathlib

open OMA.S_oeis_a141387

private theorem Rsq (n : ℕ) (a b : Fin (n + 1)) :
    (raising n a b) ^ 2 =
      if a.val = b.val + 1 then (((n - b.val) * (b.val + 1) : ℕ) : ℂ) else 0 := by
  unfold raising
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp
  · simp

private theorem cross (n : ℕ) (a b : Fin (n + 1)) : raising n a b * raising n b a = 0 := by
  unfold raising
  by_cases h : a.val = b.val + 1
  · rw [if_neg (by omega : ¬ b.val = a.val + 1)]; simp
  · rw [if_neg h]; simp

private theorem sumSq (n : ℕ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), ((raising n k j) ^ 2 + (raising n j k) ^ 2) =
      (OMA.S_oeis_a141387.triangle n k.val : ℂ) := by
  simp only [Rsq, Finset.sum_add_distrib]
  have hk := k.isLt
  rw [Fin.sum_univ_eq_sum_range (fun j => if k.val = j + 1 then
      (((n - j) * (j + 1) : ℕ) : ℂ) else 0) (n + 1),
    Fin.sum_univ_eq_sum_range (fun j => if j = k.val + 1 then
      (((n - k.val) * (k.val + 1) : ℕ) : ℂ) else 0) (n + 1)]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) (k.val + 1)]
  unfold OMA.S_oeis_a141387.triangle
  obtain ⟨kv, hkv⟩ := k
  simp only at hk ⊢
  rcases Nat.eq_zero_or_pos kv with h0 | hpos
  · subst h0
    have : ∀ j ∈ Finset.range (n + 1), (if (0:ℕ) = j + 1 then
        (((n - j) * (j + 1) : ℕ) : ℂ) else 0) = 0 := by
      intro j _; rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl this, Finset.sum_const_zero]
    split_ifs with h3
    · simp
    · have : n = 0 := by simp at h3; omega
      subst this; simp
  · obtain ⟨m, rfl⟩ : ∃ m, kv = m + 1 := ⟨kv - 1, by omega⟩
    have : ∀ j ∈ Finset.range (n + 1), (if m + 1 = j + 1 then
        (((n - j) * (j + 1) : ℕ) : ℂ) else 0) =
        if m = j then (((n - m) * (m + 1) : ℕ) : ℂ) else 0 := by
      intro j _
      by_cases hj : m = j
      · subst hj; simp
      · rw [if_neg (by omega), if_neg hj]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq (Finset.range (n + 1)) m,
      if_pos (Finset.mem_range.mpr (by omega))]
    split_ifs with h2
    · have h2' : m + 2 ≤ n := by simp at h2; omega
      obtain ⟨t, rfl⟩ : ∃ t, n = m + 1 + t := ⟨n - (m + 1), by omega⟩
      rw [show m + 1 + t - m = t + 1 by omega, show m + 1 + t - (m + 1) = t by omega]
      push_cast
      ring
    · have e1 : n = m + 1 := by simp at h2; omega
      subst e1
      rw [show m + 1 - m = 1 by omega, Nat.sub_self]
      push_cast
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := by
  intro n k
  have key : ∀ j : Fin (n + 1),
      raising n k j * raising n j k + raising n j k * raising n k j = 0 := by
    intro j; rw [cross, mul_comm, cross, add_zero]
  constructor
  · rw [Matrix.mul_apply, ← sumSq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [J₁, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    linear_combination (1 / 4 : ℂ) * key j
  · rw [Matrix.mul_apply, ← sumSq, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [J₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (-(1 / 4 : ℂ)) * key j +
      (1 / 4 : ℂ) * (raising n k j - raising n j k) * (raising n j k - raising n k j) * hI
