import OMAStatements.S_oeis_a076044

namespace OMA.R_oeis_a076044_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 ≤ k → ∀ r : ℕ, r ≤ k →
    n < ((Finset.Icc (k ^ 2 + r) (k ^ 2 + r + k)).filter Nat.Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → 2 ≤ k → ∀ r : ℕ, k < r → r ≤ 2 * k →
    n < ((Finset.Icc (k ^ 2 + r) (k ^ 2 + r + k)).filter Nat.Prime).card

section Helpers

open OMA.S_oeis_a076044

private lemma primesInSqrtInterval_eq_sq_block (m : ℕ) :
    let k := Nat.sqrt m
    let r := m - k ^ 2
    r ≤ 2 * k ∧
      primesInSqrtInterval m = ((Finset.Icc (k ^ 2 + r) (k ^ 2 + r + k)).filter Nat.Prime).card := by
  dsimp only
  have hle : (Nat.sqrt m) ^ 2 ≤ m := by rw [sq]; exact Nat.sqrt_le m
  have hlt : m < (Nat.sqrt m + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt m
  have hr : m - (Nat.sqrt m) ^ 2 ≤ 2 * Nat.sqrt m := by
    have hexp : (Nat.sqrt m + 1) ^ 2 = (Nat.sqrt m) ^ 2 + 2 * Nat.sqrt m + 1 := by ring
    omega
  have hadd : (Nat.sqrt m) ^ 2 + (m - (Nat.sqrt m) ^ 2) = m := by omega
  exact ⟨hr, by unfold primesInSqrtInterval; rw [hadd]⟩

private lemma sqrt_ge_of_sq_lt {K m : ℕ} (h : K ^ 2 < m) : K ≤ Nat.sqrt m :=
  Nat.le_sqrt.mpr (by rw [← sq]; omega)

private lemma primesInSqrtInterval_zero : primesInSqrtInterval 0 = 0 := by decide

private lemma primesInSqrtInterval_one : primesInSqrtInterval 1 = 1 := by decide

private lemma primesInSqrtInterval_two : primesInSqrtInterval 2 = 2 := by
  unfold primesInSqrtInterval
  have hs : Nat.sqrt 2 = 1 := Nat.le_antisymm
    (by
      have h : Nat.sqrt 2 < 2 := Nat.sqrt_lt'.mpr (by norm_num)
      omega)
    (Nat.le_sqrt.mpr (by norm_num))
  rw [hs]
  decide

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a076044.main := by
  intro h1 h2 n
  have _ := primesInSqrtInterval_zero
  have _ := primesInSqrtInterval_one
  have _ := primesInSqrtInterval_two
  set n' : ℕ := max 1 n
  obtain ⟨K1, hK1⟩ := h1 n' (le_max_left _ _)
  obtain ⟨K2, hK2⟩ := h2 n' (le_max_left _ _)
  set K : ℕ := max 2 (max K1 K2)
  refine ⟨K ^ 2, fun m hm => ?_⟩
  have hkK : K ≤ Nat.sqrt m := sqrt_ge_of_sq_lt hm
  have hk2 : 2 ≤ Nat.sqrt m := le_trans (le_max_left _ _) hkK
  have hk1 : K1 ≤ Nat.sqrt m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkK
  have hk2' : K2 ≤ Nat.sqrt m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hkK
  have ⟨hr, heq⟩ := primesInSqrtInterval_eq_sq_block m
  rw [heq]
  rcases le_or_gt (m - (Nat.sqrt m) ^ 2) (Nat.sqrt m) with hlow | hhigh
  · exact lt_of_le_of_lt (le_max_right 1 n) (hK1 (Nat.sqrt m) hk1 hk2 _ hlow)
  · exact lt_of_le_of_lt (le_max_right 1 n) (hK2 (Nat.sqrt m) hk2' hk2 _ hhigh hr)

end OMA.R_oeis_a076044_R1
