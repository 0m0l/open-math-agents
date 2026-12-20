import OMAStatements.S_mo_487624
import Mathlib

namespace OMA.MO487624

open OMA.S_mo_487624

open OMA.S_mo_487624

theorem main' : 
    (∀ f : Poly2, IsSingularAtOrigin f ↔ VanishesOrder f 2) ∧
    (∀ k : Nat, 1 ≤ k →
      HasMultiplicity (polyAk k) 2 ∧
      (3 ≤ k → blowupChartX (polyAk k) 2 = polyAk (k - 2)) ∧
      ¬ IsSingularAtOrigin (iterBlowupX2 ((k + 1) / 2) (polyAk k))) ∧
    (∃ D4 E6 E7 E8 X9 J10 : Poly2,
      HasMultiplicity D4 3 ∧ ¬ IsSingularAtOrigin (blowupChartX D4 3) ∧
      HasMultiplicity E6 3 ∧ ¬ IsSingularAtOrigin (blowupChartX E6 3) ∧
      HasMultiplicity E7 3 ∧ HasMultiplicity (blowupChartX E7 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartX (blowupChartX E7 3) 2) ∧
      HasMultiplicity E8 3 ∧ HasMultiplicity (blowupChartX E8 3) 2 ∧
        ¬ IsSingularAtOrigin (blowupChartY (blowupChartX E8 3) 2) ∧
      HasMultiplicity X9 4 ∧
      HasMultiplicity J10 3 ∧ HasMultiplicity (blowupChartX J10 3) 3)
    := by
  have hbl : ∀ k : Nat, 3 ≤ k →
      OMA.S_mo_487624.blowupChartX (OMA.S_mo_487624.polyAk k) 2 = OMA.S_mo_487624.polyAk (k - 2) := by
    intro k hk
    funext a b
    show (if b ≤ a + 2 then (if a + 2 - b = 0 ∧ b = 2 then (1 : Int)
          else if a + 2 - b = k + 1 ∧ b = 0 then -1 else 0) else 0)
      = (if a = 0 ∧ b = 2 then (1 : Int) else if a = k - 2 + 1 ∧ b = 0 then -1 else 0)
    by_cases h1 : a = 0 ∧ b = 2
    · rw [if_pos (by omega), if_pos (by omega), if_pos h1]
    · by_cases h2 : a = k - 2 + 1 ∧ b = 0
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
      · rw [if_neg h1, if_neg h2]
        by_cases hb : b ≤ a + 2
        · rw [if_pos hb, if_neg (by omega), if_neg (by omega)]
        · rw [if_neg hb]
  have mk : ∀ (f : Nat → Nat → Int) (m i0 j0 : Nat), (∀ i j, i + j < m → f i j = 0) →
      i0 + j0 = m → f i0 j0 ≠ 0 → OMA.S_mo_487624.HasMultiplicity f m :=
    fun _ _ i0 j0 h1 h2 h3 => And.intro h1 (Exists.intro i0 (Exists.intro j0 (And.intro h2 h3)))
  have hQ : ∀ n k : Nat, k ≤ n → 1 ≤ k →
      ¬ OMA.S_mo_487624.IsSingularAtOrigin (OMA.S_mo_487624.iterBlowupX2 ((k + 1) / 2) (OMA.S_mo_487624.polyAk k)) := by
    intro n
    induction n with
    | zero =>
      intro k h0 h1
      exact absurd h1 (by omega)
    | succ n ih =>
      intro k hk h1
      by_cases e1 : k = 1
      · subst e1
        exact fun h => absurd h.1 (by decide)
      · by_cases e2 : k = 2
        · subst e2
          exact fun h => absurd h.2.1 (by decide)
        · have e : (k + 1) / 2 = (k - 2 + 1) / 2 + 1 := by omega
          rw [e]
          show ¬ OMA.S_mo_487624.IsSingularAtOrigin
            (OMA.S_mo_487624.iterBlowupX2 ((k - 2 + 1) / 2) (OMA.S_mo_487624.blowupChartX (OMA.S_mo_487624.polyAk k) 2))
          rw [hbl k (by omega)]
          exact ih (k - 2) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨h0, hx, hy⟩ i j hij
      have c : (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) := by omega
      rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h0
      · have hx' : (1 : Int) * f 1 0 = 0 := hx
        rw [one_mul] at hx'
        exact hx'
      · have hy' : (1 : Int) * f 0 1 = 0 := hy
        rw [one_mul] at hy'
        exact hy'
    · intro h
      show f 0 0 = 0 ∧ ((0 + 1 : Nat) : Int) * f (0 + 1) 0 = 0
        ∧ ((0 + 1 : Nat) : Int) * f 0 (0 + 1) = 0
      refine ⟨h 0 0 (by omega), ?_, ?_⟩
      · rw [h (0 + 1) 0 (by omega), mul_zero]
      · rw [h 0 (0 + 1) (by omega), mul_zero]
  · intro k hk
    refine ⟨mk _ 2 0 2 ?_ rfl ?_, hbl k, hQ k k (le_refl k) hk⟩
    · intro i j h
      show (if i = 0 ∧ j = 2 then (1 : Int) else if i = k + 1 ∧ j = 0 then -1 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega)]
    · show (if (0 : Nat) = 0 ∧ (2 : Nat) = 2 then (1 : Int)
          else if (0 : Nat) = k + 1 ∧ (2 : Nat) = 0 then -1 else 0) ≠ 0
      rw [if_pos (by omega)]
      exact one_ne_zero
  · refine ⟨fun i j => if i = 3 ∧ j = 0 then 1 else 0,
      fun i j => if i = 3 ∧ j = 0 then 1 else 0,
      fun i j => if (i = 5 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then 1 else 0,
      fun i j => if i = 1 ∧ j = 2 then 1 else 0,
      fun i j => if i = 4 ∧ j = 0 then 1 else 0,
      fun i j => if i = 0 ∧ j = 3 then 1 else 0,
      mk _ 3 3 0 ?_ rfl (by decide), fun h => absurd h.1 (by decide),
      mk _ 3 3 0 ?_ rfl (by decide), fun h => absurd h.1 (by decide),
      mk _ 3 0 3 ?_ rfl (by decide), mk _ 2 2 0 ?_ rfl (by decide),
      fun h => absurd h.1 (by decide),
      mk _ 3 1 2 ?_ rfl (by decide), mk _ 2 0 2 ?_ rfl (by decide),
      fun h => absurd h.1 (by decide),
      mk _ 4 4 0 ?_ rfl (by decide),
      mk _ 3 0 3 ?_ rfl (by decide), mk _ 3 0 3 ?_ rfl (by decide)⟩
    · intro i j h
      show (if i = 3 ∧ j = 0 then (1 : Int) else 0) = 0
      rw [if_neg (by omega)]
    · intro i j h
      show (if i = 3 ∧ j = 0 then (1 : Int) else 0) = 0
      rw [if_neg (by omega)]
    · intro i j h
      show (if (i = 5 ∧ j = 0) ∨ (i = 0 ∧ j = 3) then (1 : Int) else 0) = 0
      rw [if_neg (by omega)]
    · intro a b h
      show (if b ≤ a + 3 then (if (a + 3 - b = 5 ∧ b = 0) ∨ (a + 3 - b = 0 ∧ b = 3)
          then (1 : Int) else 0) else 0) = 0
      rw [if_pos (by omega), if_neg (by omega)]
    · intro i j h
      show (if i = 1 ∧ j = 2 then (1 : Int) else 0) = 0
      rw [if_neg (by omega)]
    · intro a b h
      show (if b ≤ a + 3 then (if a + 3 - b = 1 ∧ b = 2 then (1 : Int) else 0) else 0) = 0
      rw [if_pos (by omega), if_neg (by omega)]
    · intro i j h
      show (if i = 4 ∧ j = 0 then (1 : Int) else 0) = 0
      rw [if_neg (by omega)]
    · intro i j h
      show (if i = 0 ∧ j = 3 then (1 : Int) else 0) = 0
      rw [if_neg (by omega)]
    · intro a b h
      show (if b ≤ a + 3 then (if a + 3 - b = 0 ∧ b = 3 then (1 : Int) else 0) else 0) = 0
      rw [if_pos (by omega), if_neg (by omega)]

end OMA.MO487624

theorem OMA.solution : type_of% @OMA.S_mo_487624.main := by
  exact OMA.MO487624.main'
