import OMAReductions.R_mse_5038841_R1_H2_R1

/-!
Separate eight infinite residue classes admitting affine descent certificates from
the twenty-four residual classes. The accompanying proof establishes H1.
The original Move relation is by @ymontenegro and the parent reduction by @aaddbda.
-/

namespace OMA.R_mse_5038841_R1_H2_R1_H2_R1

open OMA.S_mse_5038841 Relation

/-- Eight classes with uniform affine descent certificates. -/
def H1 : Prop := ∀ n : ℕ, 1000 ≤ n →
  n % 640 ∈ ([199, 207, 219, 351, 431, 507, 551, 559] : List ℕ) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

/-- The twenty-four remaining residue classes. -/
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n →
  n % 640 ∈ ([27, 31, 39, 47, 71, 79, 127, 159, 191, 231, 239, 287, 319, 347, 359, 367, 379, 447, 479, 511, 539, 591, 607, 639] : List ℕ) →
  ∃ m : ℕ, 0 < m ∧ m < n ∧ ReflTransGen Move n m

theorem main : H1 → H2 → OMA.R_mse_5038841_R1_H2_R1.H2 := by
  intro solved residual n hl hr
  by_cases hs : n % 640 ∈ ([199, 207, 219, 351, 431, 507, 551, 559] : List ℕ)
  · exact solved n hl hs
  · apply residual n hl
    simp only [List.mem_cons, List.mem_singleton] at hr hs ⊢
    tauto

end OMA.R_mse_5038841_R1_H2_R1_H2_R1
