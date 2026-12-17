import OMAStatements.S_mo_401958
import Mathlib
-- Credit: @pankajarm

namespace OMA.X216w2_401958

variable {A : Type} [NormedCommRing A]

theorem nsmul_le (hu : ∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖) (z : A) (m : ℕ) : ‖m • z‖ ≤ ‖z‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [succ_nsmul]
    exact (hu _ _).trans (max_le ih le_rfl)

theorem sum_le (hu : ∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖) {ι : Type} (s : Finset ι) (f : ι → A)
    (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (hu _ _).trans (max_le (h a (Finset.mem_insert_self a s)) ?_)
    exact ih (fun i hi => h i (Finset.mem_insert_of_mem hi))

def pb (hu : ∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖) : Subring A where
  carrier := {x : A | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C}
  one_mem' := ⟨‖(1 : A)‖, fun n => by simp⟩
  zero_mem' := ⟨max ‖(1 : A)‖ 0, fun n => by
    cases n with
    | zero => simp
    | succ n => simp⟩
  neg_mem' := by
    rintro x ⟨C, hC⟩
    refine ⟨C, fun n => ?_⟩
    rcases Nat.even_or_odd n with h | h
    · rw [h.neg_pow]; exact hC n
    · rw [h.neg_pow, norm_neg]; exact hC n
  mul_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    refine ⟨C * D, fun n => ?_⟩
    rw [mul_pow]
    exact (norm_mul_le _ _).trans (mul_le_mul (hC n) (hD n) (norm_nonneg _) hC0)
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    refine ⟨C * D, fun n => ?_⟩
    rw [add_pow]
    apply sum_le hu _ _ _ (mul_nonneg hC0 hD0)
    intro m _
    rw [mul_comm, ← nsmul_eq_mul]
    refine (nsmul_le hu _ _).trans ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (hC m) (hD _) (norm_nonneg _) hC0)

theorem res (A : Type) [NormedCommRing A] (hu : ∀ a b : A, ‖a + b‖ ≤ max ‖a‖ ‖b‖) :
    ∃ S : Subring A, (S : Set A) = {x : A | ∃ C : ℝ, ∀ n : ℕ, ‖x ^ n‖ ≤ C} :=
  ⟨pb hu, rfl⟩

end OMA.X216w2_401958

theorem OMA.solution : type_of% @OMA.S_mo_401958.main :=
  fun A _ hu => OMA.X216w2_401958.res A hu
