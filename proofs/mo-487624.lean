import OMAStatements.S_mo_487624
import Mathlib

open OMA.S_mo_487624

namespace Resolution

lemma singular (f : Poly2) : IsSingularAtOrigin f ↔ VanishesOrder f 2 := by
  simp only [IsSingularAtOrigin, dx, dy, Nat.cast_one, one_mul, Nat.zero_add]
  constructor
  · rintro ⟨h, hx, hy⟩ i j hij
    have cases : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
    rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  · intro h
    exact ⟨h 0 0 (by decide), h 1 0 (by decide), h 0 1 (by decide)⟩

lemma axis (n i : ℕ) (f : Poly2) : iterBlowupX2 n f i 0 = f (i + 2*n) 0 := by
  induction n generalizing f with
  | zero => simp [iterBlowupX2]
  | succ n ih =>
    rw [iterBlowupX2, ih]
    simp only [blowupChartX, Nat.zero_le, if_true, Nat.sub_zero]
    rw [show i + 2*n + 2 = i + 2*(n+1) by omega]

def curve (m n : ℕ) : Poly2 := fun i j =>
  if (i = 0 ∧ j = m) ∨ (i = m+n ∧ j = 0) then 1 else 0

lemma mult (m n : ℕ) : HasMultiplicity (curve m n) m := by
  refine ⟨?_, 0, m, by simp, by simp [curve]⟩
  intro i j h
  exact if_neg (by omega)

lemma transform (n : ℕ) (hn : n ≤ 3) :
    HasMultiplicity (blowupChartX (curve 3 n) 3) n := by
  refine ⟨?_, n, 0, by simp, ?_⟩
  · intro i j h
    unfold blowupChartX curve
    split_ifs <;> first | rfl | omega
  · simp [blowupChartX, curve, Nat.add_comm]

end Resolution

open Resolution

theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  refine ⟨singular, ?_, ?_⟩
  · intro k hk
    refine ⟨⟨?_, 0, 2, rfl, by simp [polyAk]⟩, ?_, ?_⟩
    · intro i j h
      unfold polyAk
      split_ifs <;> first | rfl | omega
    · intro h
      funext i j
      unfold blowupChartX polyAk
      split_ifs <;> first | rfl | omega
    · intro h
      let i := k + 1 - 2 * ((k + 1) / 2)
      have hi : i + 0 < 2 := by dsimp [i]; omega
      have hz := (singular _).mp h i 0 hi
      rw [axis, show i + 2 * ((k + 1) / 2) = k + 1 by dsimp [i]; omega] at hz
      simp [polyAk] at hz
  · refine ⟨curve 3 0, curve 3 1, curve 3 2, curve 3 2, curve 4 0, curve 3 3,
      mult _ _, ?_, mult _ _, ?_, mult _ _, transform _ (by decide), ?_,
      mult _ _, transform _ (by decide), ?_, mult _ _, mult _ _, transform _ (by decide)⟩
    all_goals unfold IsSingularAtOrigin; decide
