import OMAStatements.S_mo_447580
import Mathlib

namespace OMA_Helpers

lemma inner (x₂ x₃ : ℤ) (m : ℕ) : ∀ a : ℤ,
    2 * ∑ j ∈ Finset.range (m + 1), (a + (j : ℤ) * x₂ + ((m - j : ℕ) : ℤ) * x₃)
      = (m + 1) * (2 * a + m * (x₂ + x₃)) := by
  induction m with
  | zero => intro a; simp
  | succ m ih =>
    intro a
    rw [Finset.sum_range_succ', mul_add]
    have h : ∑ j ∈ Finset.range (m + 1),
        (a + ((j + 1 : ℕ) : ℤ) * x₂ + ((m + 1 - (j + 1) : ℕ) : ℤ) * x₃)
        = ∑ j ∈ Finset.range (m + 1), ((a + x₂) + (j : ℤ) * x₂ + ((m - j : ℕ) : ℤ) * x₃) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Nat.add_sub_add_right]
      push_cast
      ring
    rw [h, ih]
    simp only [Nat.sub_zero]
    push_cast
    ring

lemma outer (x₁ x₂ x₃ : ℤ) (d : ℕ) : ∀ c : ℤ,
    6 * ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - i + 1),
      ((c + (i : ℤ) * x₁) + (j : ℤ) * x₂ + ((d - i - j : ℕ) : ℤ) * x₃)
      = (d + 1) * (d + 2) * (3 * c + d * (x₁ + x₂ + x₃)) := by
  induction d with
  | zero => intro c; simp; ring
  | succ d ih =>
    intro c
    rw [Finset.sum_range_succ', mul_add]
    have h : ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1 - (i + 1) + 1),
        ((c + ((i + 1 : ℕ) : ℤ) * x₁) + (j : ℤ) * x₂ + ((d + 1 - (i + 1) - j : ℕ) : ℤ) * x₃)
        = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d - i + 1),
        (((c + x₁) + (i : ℤ) * x₁) + (j : ℤ) * x₂ + ((d - i - j : ℕ) : ℤ) * x₃) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_sub_add_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    rw [h, ih]
    have h2 := inner x₂ x₃ (d + 1) (c + ((0 : ℕ) : ℤ) * x₁)
    simp only [Nat.sub_zero]
    push_cast at h2 ⊢
    linear_combination 3 * h2

lemma choose2 (d : ℕ) : 2 * Nat.choose (d + 2) 2 = (d + 1) * (d + 2) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : Nat.choose (d + 1 + 2) 2 = Nat.choose (d + 2) 1 + Nat.choose (d + 2) 2 :=
      Nat.choose_succ_succ _ _
    rw [h, mul_add, ih, Nat.choose_one_right]
    ring

lemma choose3 (d : ℕ) : 6 * Nat.choose (d + 2) 3 = (d + 1) * (d + 2) * d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : Nat.choose (d + 1 + 2) 3 = Nat.choose (d + 2) 2 + Nat.choose (d + 2) 3 :=
      Nat.choose_succ_succ _ _
    have h2 := choose2 d
    rw [h, mul_add, ih]
    linear_combination 3 * h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_447580.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d n hd
    refine ⟨⟨fun h => by omega, fun h => ?_, fun h => ?_⟩, by norm_num⟩
    · have : d * (d + 1) ≤ 2 * n + 1 := by nlinarith
      omega
    · have : 2 * d ≤ d * (d + 1) := by nlinarith
      omega
  · intro n d a
    simp only [OMA.S_mo_447580.vdim]
    refine ⟨by ring, by norm_num, by norm_num, fun h a₁ a₂ h12 => ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left h12 (by linarith : (0 : ℤ) ≤ n + 1 - d)]
  · intro d hd
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
    have h1 := OMA_Helpers.choose2 (e + 2)
    have h2 := OMA_Helpers.choose2 e
    have h3 : Nat.choose (e + 2 + 2) 2 - Nat.choose (e + 2) 2 = 2 * (e + 2) + 1 := by
      have : 2 * Nat.choose (e + 2 + 2) 2
          = 2 * Nat.choose (e + 2) 2 + 2 * (2 * (e + 2) + 1) := by
        rw [h1, h2]; ring
      omega
    simp only [Nat.add_sub_cancel]
    refine ⟨h3, ?_, fun h => ?_⟩
    · rw [h3]; push_cast; ring
    · obtain rfl : e = 2 := by omega
      decide
  · intro d x₁ x₂ x₃
    have h := OMA_Helpers.outer x₁ x₂ x₃ d 0
    have h3 : (6 : ℤ) * (Nat.choose (d + 2) 3 : ℤ) = (d + 1) * (d + 2) * d := by
      exact_mod_cast OMA_Helpers.choose3 d
    simp only [zero_add, mul_zero] at h
    unfold OMA.S_mo_447580.sym3Chern1
    have h6 : (6 : ℤ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h6
    rw [h]
    linear_combination -(x₁ + x₂ + x₃) * h3
