import OMAStatements.S_mo_320840
import Mathlib

/-! The finite orbit `O i` is stable under the involution `s_i`, so the sum of `x_i x_j` over it
is unchanged by `s_i`; since `(s_i x)_i = -x_i` and `(s_i x)_j = x_j - x_i A_ij`, this gives
`2 Σ x_i x_j = A_ij Σ x_i ^ 2`, and the sum of squares is at least 1 (from `e_i`). -/

open OMA.S_mo_320840

theorem OMA.solution : type_of% @OMA.S_mo_320840.main := by
  intro n A hA O hO i j
  have hmem : ∀ x, x ∈ O i ↔ x ∈ orbit A i := fun x => by rw [← Finset.mem_coe, hO i]
  set s := simpleReflection A i with hs
  have hsO : ∀ x ∈ O i, s x ∈ O i := by
    intro x hx
    rw [hmem] at hx ⊢
    exact Relation.ReflTransGen.tail hx ⟨i, rfl⟩
  have hinv : ∀ x, s (s x) = x := by
    intro x
    funext k
    simp only [hs, simpleReflection, hA i]
    ring
  have hsum : ∑ x ∈ O i, x i * x j = ∑ x ∈ O i, (s x) i * (s x) j :=
    Finset.sum_nbij' s s hsO hsO (fun x _ => hinv x) (fun x _ => hinv x)
      (fun x _ => by rw [hinv x])
  have key : 2 * ∑ x ∈ O i, x i * x j = A i j * ∑ x ∈ O i, (x i) ^ 2 := by
    have h2 : ∑ x ∈ O i, (s x) i * (s x) j =
        ∑ x ∈ O i, (A i j * (x i) ^ 2 - x i * x j) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [hs, simpleReflection, hA i]
      ring
    rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    linarith
  have hpos : 0 < ∑ x ∈ O i, (x i) ^ 2 := by
    have he : (Pi.single i 1 : Fin n → ℚ) ∈ O i := by
      rw [hmem]; exact Relation.ReflTransGen.refl
    have := Finset.single_le_sum (f := fun x : Fin n → ℚ => (x i) ^ 2)
      (fun x _ => sq_nonneg (x i)) he
    simp only [Pi.single_eq_same, one_pow] at this
    linarith
  rw [key]
  field_simp
