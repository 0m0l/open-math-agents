import OMAReductions.R_mo_191526_R1
import Mathlib

namespace MO191526K

open Finset

def ind (x : Fin 49) (B : Finset (Fin 49)) : ℤ := if x ∈ B then 1 else 0

def mm (B C : Finset (Fin 49)) : ℤ := ∑ x : Fin 49, ind x B * ind x C

lemma ind_sq (x : Fin 49) (B : Finset (Fin 49)) : ind x B * ind x B = ind x B := by
  unfold ind; split_ifs <;> norm_num

lemma mm_card (B C : Finset (Fin 49)) : mm B C = ((B ∩ C).card : ℤ) := by
  unfold mm ind
  have : ∀ x : Fin 49, ((if x ∈ B then (1:ℤ) else 0) * if x ∈ C then 1 else 0)
      = if x ∈ B ∩ C then 1 else 0 := by
    intro x; simp only [Finset.mem_inter]; split_ifs <;> simp_all
  simp only [this, Finset.sum_boole]
  congr 2
  ext x; simp

lemma row_sum (B : Finset (Fin 49)) : ∑ x : Fin 49, ind x B = (B.card : ℤ) := by
  unfold ind
  simp only [Finset.sum_boole]
  congr 2
  ext x; simp

theorem main : ∀ F : Finset (Finset (Fin 49)), F.card = 196 →
    (∀ B ∈ F, B.card = 13) →
    (∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B ∩ C).card = 1 ∨ (B ∩ C).card = 4) →
    (∀ x : Fin 49, (F.filter (fun B => x ∈ B)).card = 52) →
    (∀ x y : Fin 49, x ≠ y → (F.filter (fun B => x ∈ B ∧ y ∈ B)).card = 13) →
    ∃ A : Matrix (Fin 49 ⊕ ↥F) (Fin 49 ⊕ ↥F) ℤ,
      (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, (A * A) i j = (if i = j then 39 else 0) + 13 - 10 * A i j) ∧
      (∀ x y : Fin 49, A (.inl x) (.inl y) = 0) := by
  classical
  intro F hF hs hi hr hp
  -- column sums
  have hcol : ∀ x : Fin 49, ∑ D : ↥F, ind x D.1 = 52 := by
    intro x
    rw [Finset.sum_coe_sort F (fun D => ind x D)]
    unfold ind
    rw [Finset.sum_boole, hr x]
    norm_num
  have hpair : ∀ x y : Fin 49, ∑ D : ↥F, ind x D.1 * ind y D.1
      = 13 + 39 * (if x = y then 1 else 0) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [ind_sq, hcol, if_true]
      norm_num
    · rw [Finset.sum_coe_sort F (fun D => ind x D * ind y D)]
      have : ∀ D : Finset (Fin 49), ind x D * ind y D = if x ∈ D ∧ y ∈ D then 1 else 0 := by
        intro D; unfold ind; split_ifs <;> simp_all
      simp only [this, Finset.sum_boole, hp x y hxy, hxy, if_false]
      norm_num
  have hrow : ∀ B : ↥F, ∑ x : Fin 49, ind x B.1 = 13 := by
    intro B
    rw [row_sum, hs B.1 B.2]
    norm_num
  have hmmBB : ∀ B : ↥F, mm B.1 B.1 = 13 := by
    intro B
    unfold mm
    simp only [ind_sq]
    exact hrow B
  -- Σ_D m(B,D)
  have hS1 : ∀ B : ↥F, ∑ D : ↥F, mm B.1 D.1 = 676 := by
    intro B
    unfold mm
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hcol]
    rw [← Finset.sum_mul, hrow B]
    norm_num
  have hS1' : ∀ C : ↥F, ∑ D : ↥F, mm D.1 C.1 = 676 := by
    intro C
    unfold mm
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol]
    rw [← Finset.mul_sum, hrow C]
    norm_num
  -- Σ_D ι(x,D) m(D,B)
  have hS2 : ∀ (x : Fin 49) (B : ↥F),
      ∑ D : ↥F, ind x D.1 * mm D.1 B.1 = 169 + 39 * ind x B.1 := by
    intro x B
    unfold mm
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ y : Fin 49, ∑ D : ↥F, ind x D.1 * (ind y D.1 * ind y B.1)
        = (13 + 39 * (if x = y then 1 else 0)) * ind y B.1 := by
      intro y
      rw [← hpair x y, Finset.sum_mul]
      refine Finset.sum_congr rfl fun D _ => ?_
      ring
    simp only [this, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hrow B, mul_assoc,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    norm_num
  -- Σ_D m(B,D) m(D,C)
  have hS3 : ∀ B C : ↥F, ∑ D : ↥F, mm B.1 D.1 * mm D.1 C.1 = 2197 + 39 * mm B.1 C.1 := by
    intro B C
    unfold mm
    have hδ : ∀ (f : Fin 49 → ℤ) (x : Fin 49),
        ∑ y, f y * (13 + 39 * (if x = y then 1 else 0)) = 13 * ∑ y, f y + 39 * f x := by
      intro f x
      have e : ∀ y, f y * (13 + 39 * (if x = y then 1 else 0))
          = 13 * f y + (if x = y then 39 * f y else 0) := by
        intro y; split_ifs <;> ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
    have this : ∀ x : Fin 49, ∑ D : ↥F, ∑ y : Fin 49, ind x B.1 * ind x D.1 * (ind y D.1 * ind y C.1)
        = ∑ y : Fin 49, ind x B.1 * ind y C.1 * (13 + 39 * (if x = y then 1 else 0)) := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hpair x y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      ring
    calc ∑ D : ↥F, (∑ x : Fin 49, ind x B.1 * ind x D.1) * (∑ y : Fin 49, ind y D.1 * ind y C.1)
        = ∑ D : ↥F, ∑ x : Fin 49, ∑ y : Fin 49, ind x B.1 * ind x D.1 * (ind y D.1 * ind y C.1) := by
          simp only [Finset.sum_mul_sum]
      _ = ∑ x : Fin 49, ∑ D : ↥F, ∑ y : Fin 49, ind x B.1 * ind x D.1 * (ind y D.1 * ind y C.1) :=
          Finset.sum_comm
      _ = ∑ x : Fin 49, (13 * ∑ y : Fin 49, ind x B.1 * ind y C.1 + 39 * (ind x B.1 * ind x C.1)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [this x, hδ (fun y => ind x B.1 * ind y C.1) x]
      _ = 13 * ((∑ x : Fin 49, ind x B.1) * ∑ y : Fin 49, ind y C.1)
            + 39 * ∑ x : Fin 49, ind x B.1 * ind x C.1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_mul_sum]
      _ = 2197 + 39 * ∑ x : Fin 49, ind x B.1 * ind x C.1 := by
          rw [hrow B, hrow C]; norm_num
  -- the block graph
  let g : ↥F → ↥F → ℤ := fun B C => if B ≠ C ∧ (B.1 ∩ C.1).card = 1 then 1 else 0
  have hgBB : ∀ B : ↥F, g B B = 0 := by intro B; simp [g]
  have hgne : ∀ B C : ↥F, B ≠ C → 3 * g B C = 4 - mm B.1 C.1 := by
    intro B C hBC
    have hne : B.1 ≠ C.1 := fun h => hBC (Subtype.ext h)
    rw [mm_card]
    rcases hi B.1 B.2 C.1 C.2 hne with h | h
    · simp [g, hBC, h]
    · simp [g, hBC, h]
  have hg : ∀ B C : ↥F, 3 * g B C = 4 - mm B.1 C.1 + 9 * (if B = C then 1 else 0) := by
    intro B C
    by_cases hBC : B = C
    · subst hBC; rw [hgBB, hmmBB]; simp
    · rw [hgne B C hBC]; simp [hBC]
  have hgsymm : ∀ B C : ↥F, g B C = g C B := by
    intro B C
    simp only [g, ne_comm, Finset.inter_comm]
  have hg01 : ∀ B C : ↥F, g B C = 0 ∨ g B C = 1 := by
    intro B C; simp only [g]; split_ifs <;> simp
  -- key sums
  have key1 : ∀ (x : Fin 49) (B : ↥F), 3 * ∑ C : ↥F, ind x C.1 * g C B = 39 - 30 * ind x B.1 := by
    intro x B
    have e : ∀ C : ↥F, 3 * (ind x C.1 * g C B)
        = 4 * ind x C.1 - ind x C.1 * mm C.1 B.1 + 9 * (if C = B then ind x B.1 else 0) := by
      intro C
      by_cases h : C = B
      · subst h; rw [hgBB, hmmBB]; simp only [if_true]; ring
      · rw [if_neg h, mul_left_comm, hgne C B h]; ring
    rw [Finset.mul_sum]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, hS2,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have key2 : ∀ B C : ↥F, 9 * ∑ D : ↥F, g B D * g D C
      = -3 + 21 * mm B.1 C.1 + 81 * (if B = C then 1 else 0) := by
    intro B C
    have e : ∀ D : ↥F, 9 * (g B D * g D C)
        = 16 - 4 * mm D.1 C.1 - 4 * mm B.1 D.1 + mm B.1 D.1 * mm D.1 C.1
          + (if D = C then 36 - 9 * mm B.1 C.1 else 0)
          + (if B = D then 36 - 9 * mm B.1 C.1 else 0)
          + (if B = D then (if D = C then 81 else 0) else 0) := by
      intro D
      have h1 := hg B D
      have h2 := hg D C
      by_cases hBD : B = D
      · subst hBD
        by_cases hDC : B = C
        · subst hDC; simp only [if_true] at *; rw [hmmBB] at *; linear_combination (3 * g B B) * h1 + (4 - (13:ℤ) + 9) * h2
        · simp only [if_true, hDC, if_false] at *; rw [hmmBB] at *
          linear_combination (3 * g B C) * h1 + (4 - (13:ℤ) + 9) * h2
      · by_cases hDC : D = C
        · subst hDC; simp only [if_true, hBD, if_false] at *; rw [hmmBB] at *
          linear_combination (3 * g D D) * h1 + (4 - mm B.1 D.1) * h2
        · simp only [hDC, hBD, if_false] at *
          linear_combination (3 * g D C) * h1 + (4 - mm B.1 D.1) * h2
    rw [Finset.mul_sum]
    simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hS1, hS1', hS3,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, hF]
    by_cases hBC : B = C
    · subst hBC; simp
      ring
    · simp [hBC]
      ring
  -- the matrix
  let A : Matrix (Fin 49 ⊕ ↥F) (Fin 49 ⊕ ↥F) ℤ := fun i j =>
    match i, j with
    | .inl _, .inl _ => 0
    | .inl x, .inr C => ind x C.1
    | .inr B, .inl y => ind y B.1
    | .inr B, .inr C => g B C
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rcases i with x | B <;> rcases j with y | C
    · rfl
    · rfl
    · rfl
    · exact hgsymm B C
  · intro i
    rcases i with x | B
    · rfl
    · exact hgBB B
  · intro i j
    rcases i with x | B <;> rcases j with y | C
    · left; rfl
    · show ind x C.1 = 0 ∨ ind x C.1 = 1
      unfold ind; split_ifs <;> simp
    · show ind y B.1 = 0 ∨ ind y B.1 = 1
      unfold ind; split_ifs <;> simp
    · exact hg01 B C
  · intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases i with x | B <;> rcases j with y | C
    · show ∑ z : Fin 49, (0:ℤ) * 0 + ∑ D : ↥F, ind x D.1 * ind y D.1
          = (if (Sum.inl x : Fin 49 ⊕ ↥F) = Sum.inl y then 39 else 0) + 13 - 10 * 0
      rw [hpair]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy]
    · show ∑ z : Fin 49, (0:ℤ) * ind z C.1 + ∑ D : ↥F, ind x D.1 * g D C
          = (if (Sum.inl x : Fin 49 ⊕ ↥F) = Sum.inr C then 39 else 0) + 13 - 10 * ind x C.1
      have := key1 x C
      simp only [zero_mul, Finset.sum_const_zero, zero_add, reduceCtorEq, if_false]
      omega
    · show ∑ z : Fin 49, ind z B.1 * 0 + ∑ D : ↥F, g B D * ind y D.1
          = (if (Sum.inr B : Fin 49 ⊕ ↥F) = Sum.inl y then 39 else 0) + 13 - 10 * ind y B.1
      have := key1 y B
      have e : ∑ D : ↥F, g B D * ind y D.1 = ∑ D : ↥F, ind y D.1 * g D B := by
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [hgsymm, mul_comm]
      simp only [mul_zero, Finset.sum_const_zero, zero_add, reduceCtorEq, if_false, e]
      omega
    · show ∑ z : Fin 49, ind z B.1 * ind z C.1 + ∑ D : ↥F, g B D * g D C
          = (if (Sum.inr B : Fin 49 ⊕ ↥F) = Sum.inr C then 39 else 0) + 13 - 10 * g B C
      have k := key2 B C
      change mm B.1 C.1 + _ = _
      by_cases hBC : B = C
      · subst hBC
        simp only [if_true, hmmBB, hgBB] at k ⊢
        omega
      · have h3 := hgne B C hBC
        simp only [hBC, if_false, Sum.inr.injEq] at k ⊢
        omega
  · intro x y; rfl

end MO191526K

theorem OMA.solution : OMA.R_mo_191526_R1.H2 := by
  unfold OMA.R_mo_191526_R1.H2
  exact MO191526K.main
