import OMAStatements.S_mo_443214
import Mathlib

namespace OMA.MO443214

open OMA.S_mo_443214

open OMA.S_mo_443214

theorem main' : 
    ∀ (A : Type) [Ring A] (ν : A → NNReal),
      ν 0 = 0 →
      ν 1 = 1 →
      (∀ a b : A, ν (a * b) = ν a * ν b) →
      (∀ a b : A, ν (a + b) ≤ max (ν a) (ν b)) →
      (∀ a b : A, ν (a + b) ≤ ν a + ν b) ∧
      (∀ a : A, ν (-a) = ν a) ∧
      (∀ a b : A, ν a ≠ ν b → ν (a + b) = max (ν a) (ν b))
    := by
  intro A _ ν _ h1 hmul hmax
  have hneg1 : ν (-1) = 1 := by
    have h := hmul (-1) (-1)
    rw [neg_mul_neg, one_mul, h1] at h
    have hr : (ν (-1) : ℝ) * (ν (-1) : ℝ) = 1 := by exact_mod_cast h.symm
    have hx : (ν (-1) : ℝ) = 1 := by nlinarith [NNReal.coe_nonneg (ν (-1))]
    exact_mod_cast hx
  have hneg : ∀ a : A, ν (-a) = ν a := by
    intro a
    have h := hmul (-1) a
    rw [neg_one_mul, hneg1, one_mul] at h
    exact h
  have key : ∀ a b : A, ν a < ν b → ν (a + b) = ν b := by
    intro a b hab
    apply le_antisymm
    · exact (hmax a b).trans (max_le hab.le le_rfl)
    · have h := hmax (a + b) (-a)
      rw [add_neg_cancel_comm, hneg] at h
      rcases le_max_iff.mp h with h' | h'
      · exact h'
      · exact absurd h' (not_le.mpr hab)
  refine ⟨fun a b => (hmax a b).trans (max_le le_self_add le_add_self), hneg, ?_⟩
  intro a b hne
  rcases lt_or_gt_of_ne hne with h | h
  · rw [key a b h, max_eq_right h.le]
  · rw [add_comm, key b a h, max_eq_left h.le]

end OMA.MO443214

theorem OMA.solution : type_of% @OMA.S_mo_443214.main := by
  exact OMA.MO443214.main'
