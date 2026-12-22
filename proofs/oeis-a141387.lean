import OMAStatements.S_oeis_a141387
import Mathlib

namespace OMA.W225

open OMA.S_oeis_a141387

lemma cross (n : ℕ) (k j : Fin (n + 1)) : raising n k j * raising n j k = 0 := by
  unfold raising
  by_cases h : k.val = j.val + 1
  · have : ¬ j.val = k.val + 1 := by omega
    simp only [this, if_false, mul_zero]
  · simp [h]

lemma sq_sqrt_c (x : ℕ) : ((Real.sqrt (x : ℝ) : ℂ)) * ((Real.sqrt (x : ℝ) : ℂ)) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  simp

lemma sumA (n : ℕ) (k : Fin (n + 1)) :
    ∑ j, raising n k j * raising n k j = (((n - (k.val - 1)) * k.val : ℕ) : ℂ) := by
  unfold raising
  rcases Nat.eq_zero_or_pos k.val with h0 | hpos
  · simp [h0]
  · obtain ⟨k', hk'⟩ : ∃ k', k.val = k' + 1 := ⟨k.val - 1, by omega⟩
    have hk'lt : k' < n + 1 := by omega
    rw [Finset.sum_eq_single (⟨k', hk'lt⟩ : Fin (n + 1))]
    · simp only [hk', if_true]
      rw [sq_sqrt_c]
      simp
    · intro b _ hb
      have : ¬ k.val = b.val + 1 := by
        intro h; apply hb; ext; simp; omega
      simp [this]
    · simp

lemma sumB (n : ℕ) (k : Fin (n + 1)) :
    ∑ j, raising n j k * raising n j k = (((n - k.val) * (k.val + 1) : ℕ) : ℂ) := by
  unfold raising
  by_cases hk : k.val < n
  · rw [Finset.sum_eq_single (⟨k.val + 1, by omega⟩ : Fin (n + 1))]
    · simp only [if_true]
      rw [sq_sqrt_c]
    · intro b _ hb
      have : ¬ b.val = k.val + 1 := by
        intro h; apply hb; ext; simp; omega
      simp [this]
    · simp
  · have hkn : n - k.val = 0 := by omega
    have hz : ∀ b : Fin (n + 1), ¬ b.val = k.val + 1 := fun b => by omega
    simp [hkn, hz]

lemma tri (n : ℕ) (k : Fin (n + 1)) :
    (((n - (k.val - 1)) * k.val : ℕ) : ℂ) + (((n - k.val) * (k.val + 1) : ℕ) : ℂ)
      = (triangle n k.val : ℂ) := by
  rw [← Nat.cast_add]
  congr 1
  unfold triangle
  have hk := k.isLt
  rcases Nat.eq_zero_or_pos k.val with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨k', hk'⟩ : ∃ k', k.val = k' + 1 := ⟨k.val - 1, by omega⟩
    rw [hk']
    obtain ⟨r, hr⟩ : ∃ r, n = k' + 1 + r := ⟨n - (k' + 1), by omega⟩
    subst hr
    have e1 : k' + 1 + r - (k' + 1 - 1) = r + 1 := by omega
    have e2 : k' + 1 + r - (k' + 1) = r := by omega
    rw [e1, e2]
    ring

theorem aux : ∀ (n : ℕ) (k : Fin (n + 1)),
    (J₁ n * J₁ n) k k = (triangle n k.val : ℂ) / 4 ∧
    (J₂ n * J₂ n) k k = (triangle n k.val : ℂ) / 4 := by
  intro n k
  have hA := sumA n k
  have hB := sumB n k
  have hT := tri n k
  have hC : ∑ j, raising n k j * raising n j k = 0 :=
    Finset.sum_eq_zero (fun j _ => cross n k j)
  constructor
  · simp only [J₁, Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    have : ∀ j, 1 / 2 * (raising n k j + raising n j k) * (1 / 2 * (raising n j k + raising n k j))
        = (1 / 4 : ℂ) * (raising n k j * raising n k j) + (1 / 4 : ℂ) * (raising n j k * raising n j k)
          + (1 / 2 : ℂ) * (raising n k j * raising n j k) := by intro j; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB, hC]
    rw [← hT]; ring
  · simp only [J₂, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, smul_eq_mul]
    have : ∀ j, -Complex.I / 2 * (raising n k j - raising n j k) * (-Complex.I / 2 * (raising n j k - raising n k j))
        = (1 / 4 : ℂ) * (raising n k j * raising n k j) + (1 / 4 : ℂ) * (raising n j k * raising n j k)
          + (-1 / 2 : ℂ) * (raising n k j * raising n j k) := by
      intro j
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (1/4 : ℂ) * (raising n k j - raising n j k) * (raising n j k - raising n k j) * hI
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hA, hB, hC]
    rw [← hT]; ring

end OMA.W225

theorem OMA.solution : type_of% @OMA.S_oeis_a141387.main := OMA.W225.aux
