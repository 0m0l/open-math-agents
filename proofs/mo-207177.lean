import OMAStatements.S_mo_207177
import Mathlib

namespace OMA.MO207177

open OMA.S_mo_207177

open OMA.S_mo_207177

theorem main' : 
    (∀ (i : Nat) (m1 m2 p1 p2 : Int),
      InMSCone i m1 m2 p1 p2 ↔ InMSPolyhedron i m1 m2 p1 p2) ∧
    (∀ (vanishes : LocalCohomVanishing) (m1 m2 n1 n2 : Int),
      m1 ≤ n1 → m2 ≤ n2 →
      IsBigradedRegular vanishes m1 m2 → IsBigradedRegular vanishes n1 n2) ∧
    (∀ (vanishes : LocalCohomVanishing) (r m1 m2 : Int),
      TotalDegRegLe vanishes r → r ≤ m1 + m2 → IsBigradedRegular vanishes m1 m2) ∧
    (∀ (a b m1 m2 : Int),
      IsBigradedRegular (p1p1ShiftVanishes a b) m1 m2 ↔ (a ≤ m1 ∧ b ≤ m2))
    := by
  have MK : ∀ (i : Nat) (m1 m2 p1 p2 : Int) (l1 l2 : Nat), l1 + l2 + 1 = i →
      m1 - (l1 : Int) ≤ p1 → m2 - (l2 : Int) ≤ p2 → OMA.S_mo_207177.InMSCone i m1 m2 p1 p2 := by
    intro i m1 m2 p1 p2 l1 l2 h1 h2 h3
    show ∃ l1 l2 : Nat, l1 + l2 + 1 = i ∧ m1 - (l1 : Int) ≤ p1 ∧ m2 - (l2 : Int) ≤ p2
    exact ⟨l1, l2, h1, h2, h3⟩
  have V2 : ∀ (a b p1 p2 : Int), OMA.S_mo_207177.p1p1ShiftVanishes a b 2 p1 p2 ↔
      ¬ ((p1 ≤ a - 2 ∧ b ≤ p2) ∨ (a ≤ p1 ∧ p2 ≤ b - 2)) := by
    intro a b p1 p2
    show (if (2 : Nat) = 2 then ¬ ((p1 ≤ a - 2 ∧ b ≤ p2) ∨ (a ≤ p1 ∧ p2 ≤ b - 2))
        else if (2 : Nat) = 3 then ¬ (p1 ≤ a - 2 ∧ p2 ≤ b - 2) else True) ↔ _
    rw [if_pos rfl]
  have V3 : ∀ (a b p1 p2 : Int), OMA.S_mo_207177.p1p1ShiftVanishes a b 3 p1 p2 ↔
      ¬ (p1 ≤ a - 2 ∧ p2 ≤ b - 2) := by
    intro a b p1 p2
    show (if (3 : Nat) = 2 then ¬ ((p1 ≤ a - 2 ∧ b ≤ p2) ∨ (a ≤ p1 ∧ p2 ≤ b - 2))
        else if (3 : Nat) = 3 then ¬ (p1 ≤ a - 2 ∧ p2 ≤ b - 2) else True) ↔ _
    rw [if_neg (by decide), if_pos rfl]
  have Vo : ∀ (a b : Int) (i : Nat) (p1 p2 : Int), i ≠ 2 → i ≠ 3 →
      OMA.S_mo_207177.p1p1ShiftVanishes a b i p1 p2 := by
    intro a b i p1 p2 h2 h3
    show (if i = 2 then ¬ ((p1 ≤ a - 2 ∧ b ≤ p2) ∨ (a ≤ p1 ∧ p2 ≤ b - 2))
        else if i = 3 then ¬ (p1 ≤ a - 2 ∧ p2 ≤ b - 2) else True)
    rw [if_neg h2, if_neg h3]
    trivial
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i m1 m2 p1 p2
    constructor
    · rintro ⟨l1, l2, h1, h2, h3⟩
      show 1 ≤ i ∧ m1 - ((i - 1 : Nat) : Int) ≤ p1 ∧ m2 - ((i - 1 : Nat) : Int) ≤ p2 ∧
        m1 + m2 - ((i - 1 : Nat) : Int) ≤ p1 + p2
      omega
    · intro h
      have h' : 1 ≤ i ∧ m1 - ((i - 1 : Nat) : Int) ≤ p1 ∧ m2 - ((i - 1 : Nat) : Int) ≤ p2 ∧
        m1 + m2 - ((i - 1 : Nat) : Int) ≤ p1 + p2 := h
      exact MK i m1 m2 p1 p2 (Int.toNat (m1 - p1)) (i - 1 - Int.toNat (m1 - p1))
        (by omega) (by omega) (by omega)
  · intro v m1 m2 n1 n2 h1 h2 h
    refine And.intro ?_ ?_
    · intro p1 p2 hp
      exact h.1 p1 p2 (by omega)
    · intro i p1 p2 hi hc
      obtain ⟨l1, l2, e, a, b⟩ := hc
      exact h.2 i p1 p2 hi (MK i m1 m2 p1 p2 l1 l2 e (by omega) (by omega))
  · intro v r m1 m2 h hr
    refine And.intro ?_ ?_
    · intro p1 p2 hp
      exact h 0 p1 p2 (by omega)
    · intro i p1 p2 _ hc
      obtain ⟨l1, l2, e, a, b⟩ := hc
      exact h i p1 p2 (by omega)
  · intro a b m1 m2
    constructor
    · intro h
      have hB := h.2
      constructor
      · by_contra hlt
        have hc : OMA.S_mo_207177.InMSCone 2 m1 m2 (m1 - 1) (max m2 b) :=
          MK 2 m1 m2 (m1 - 1) (max m2 b) 1 0 (by omega) (by omega) (by omega)
        have hv := (V2 a b (m1 - 1) (max m2 b)).mp (hB 2 (m1 - 1) (max m2 b) (by omega) hc)
        exact hv (Or.inl ⟨by omega, by omega⟩)
      · by_contra hlt
        have hc : OMA.S_mo_207177.InMSCone 2 m1 m2 (max m1 a) (m2 - 1) :=
          MK 2 m1 m2 (max m1 a) (m2 - 1) 0 1 (by omega) (by omega) (by omega)
        have hv := (V2 a b (max m1 a) (m2 - 1)).mp (hB 2 (max m1 a) (m2 - 1) (by omega) hc)
        exact hv (Or.inr ⟨by omega, by omega⟩)
    · rintro ⟨ha, hb⟩
      refine And.intro ?_ ?_
      · intro p1 p2 _
        exact Vo a b 0 p1 p2 (by decide) (by decide)
      · intro i p1 p2 _ hc
        obtain ⟨l1, l2, e, h1, h2⟩ := hc
        by_cases c2 : i = 2
        · subst c2
          refine (V2 a b p1 p2).mpr ?_
          omega
        · by_cases c3 : i = 3
          · subst c3
            refine (V3 a b p1 p2).mpr ?_
            omega
          · exact Vo a b i p1 p2 c2 c3

end OMA.MO207177

theorem OMA.solution : type_of% @OMA.S_mo_207177.main := by
  exact OMA.MO207177.main'
