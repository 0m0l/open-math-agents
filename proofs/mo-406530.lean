import OMAStatements.S_mo_406530
import Mathlib

open OMA.S_mo_406530

namespace OMA_Helpers

theorem action (n : ℕ) (h : Fin n → Fin n → ℝ)
    (hs : ∀ i j, h j i = h i j) (ht : ∑ k, h k k = 0)
    (i j : Fin n) : rmAction rmConst h i j = -h i j := by
  by_cases hij : i = j
  · subst j
    simp [rmAction, rmConst, sub_mul, Finset.sum_sub_distrib, ite_mul, ht]
  · simp [rmAction, rmConst, hij, ite_mul, hs i j]

theorem bound (n : ℕ) (Rm : Fin n → Fin n → Fin n → Fin n → ℝ)
    (r h : Fin n → Fin n → ℝ) (κ lam : ℝ)
    (hr : 0 ≤ tensorInner r h)
    (hc : -κ * tensorInner h h ≤ tensorInner (rmAction Rm h) h)
    (hp : 0 < tensorInner h h)
    (he : ∀ i j, lichnerowiczOp Rm r h i j = lam * h i j) :
    -(2 * ((n : ℝ) - 1) + 2 * κ) ≤ lam := by
  have eq : lam * tensorInner h h = tensorInner r h +
      2 * tensorInner (rmAction Rm h) h - 2 * ((n : ℝ) - 1) * tensorInner h h := by
    unfold tensorInner
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc lam, ← he]
    unfold lichnerowiczOp
    ring
  apply le_of_mul_le_mul_right _ hp
  linarith

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_406530.main := by
  refine ⟨?_, action, ?_, bound⟩
  · intro n i j
    by_cases hij : i = j
    · subst j
      simp [rmConst, Finset.sum_sub_distrib]
    · simp [rmConst, hij]
  · intro n r h lam hs ht hr hp he
    have hc : -(1 : ℝ) * tensorInner h h ≤ tensorInner (rmAction rmConst h) h := by
      simp [tensorInner, action n h hs ht, Finset.sum_neg_distrib]
    have hb := bound n rmConst r h 1 lam hr hc hp he
    linarith
