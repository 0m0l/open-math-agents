import OMAStatements.S_mo_358875

-- Credit: @mjkang-estrella

namespace OMA.P_mo_358875

open OMA.S_mo_358875

variable {K : Type} [Field K]

section vals
variable (A : K)
@[simp] lemma cup00 : cup A 0 0 = 0 := by simp [cup]
@[simp] lemma cup01 : cup A 0 1 = A := by simp [cup]
@[simp] lemma cup10 : cup A 1 0 = -A⁻¹ := by simp [cup]
@[simp] lemma cup11 : cup A 1 1 = 0 := by simp [cup]
@[simp] lemma cap00 : cap A 0 0 = 0 := by simp [cap]
@[simp] lemma cap01 : cap A 0 1 = -A := by simp [cap]
@[simp] lemma cap10 : cap A 1 0 = A⁻¹ := by simp [cap]
@[simp] lemma cap11 : cap A 1 1 = 0 := by simp [cap]
end vals

lemma one2 (a b : Fin 2) : (1 : Matrix (Fin 2) (Fin 2) K) a b = if a = b then 1 else 0 :=
  Matrix.one_apply

lemma one22 (p q : Fin 2 × Fin 2) :
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) K) p q = if p = q then 1 else 0 :=
  Matrix.one_apply

lemma zig1 (A : K) (hA : A ≠ 0) (x y : Fin 2) :
    ∑ a : Fin 2, cap A x a * cup A a y = (1 : Matrix (Fin 2) (Fin 2) K) x y := by
  rw [one2]; fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two] <;> field_simp

lemma zig2 (A : K) (hA : A ≠ 0) (x y : Fin 2) :
    ∑ a : Fin 2, cup A y a * cap A a x = (1 : Matrix (Fin 2) (Fin 2) K) x y := by
  rw [one2]; fin_cases x <;> fin_cases y <;> simp [Fin.sum_univ_two] <;> field_simp

lemma loop (A : K) (hA : A ≠ 0) :
    ∑ a : Fin 2, ∑ b : Fin 2, cap A a b * cup A a b = -A ^ 2 - A⁻¹ ^ 2 := by
  simp [Fin.sum_univ_two]; field_simp; ring

lemma r2a (A : K) (hA : A ≠ 0) : crossing A * crossingInv A = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [one22]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, crossing, crossingInv, tl,
      one22] <;> field_simp <;> ring

lemma r2b (A : K) (hA : A ≠ 0) : crossingInv A * crossing A = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [one22]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, crossing, crossingInv, tl,
      one22] <;> field_simp <;> ring

set_option maxHeartbeats 4000000 in
lemma r3 (A : K) (hA : A ≠ 0) :
    tensL (crossing A) * tensR (crossing A) * tensL (crossing A) =
      tensR (crossing A) * tensL (crossing A) * tensR (crossing A) := by
  ext ⟨a, b, c⟩ ⟨d, e, f⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, crossing, tl, tensL, tensR,
      one22, one2] <;> field_simp <;> ring

lemma slide (A : K) (hA : A ≠ 0) :
    capRight A * tensL (crossing A) = capLeft A * tensR (crossingInv A) := by
  ext y ⟨d, e, f⟩
  fin_cases y <;> fin_cases d <;> fin_cases e <;> fin_cases f <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, crossing, crossingInv, tl,
      tensL, tensR, capLeft, capRight, one22, one2] <;> field_simp <;> ring_nf <;> simp

lemma r1a (A : K) (hA : A ≠ 0) :
    closeRight A (crossing A) = (-A ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext y x
  fin_cases y <;> fin_cases x <;>
    simp [closeRight, Fin.sum_univ_two, crossing, tl, one22, one2] <;> field_simp <;> ring

lemma r1b (A : K) (hA : A ≠ 0) :
    closeRight A (crossingInv A) = (-A⁻¹ ^ 3) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext y x
  fin_cases y <;> fin_cases x <;>
    simp [closeRight, Fin.sum_univ_two, crossingInv, tl, one22, one2] <;> field_simp <;> ring

end OMA.P_mo_358875

open OMA.P_mo_358875 in
theorem OMA.solution : type_of% @OMA.S_mo_358875.main := by
  intro K _ A hA
  exact ⟨zig1 A hA, zig2 A hA, loop A hA, r2a A hA, r2b A hA, r3 A hA, slide A hA, r1a A hA,
    r1b A hA⟩
