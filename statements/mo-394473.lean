import Mathlib

/-!
Source: https://mathoverflow.net/questions/394473
Credit: @Kay0k1

Degree zero with compact supports. On spaces with open path components, compactly supported functions constant along paths (singular zero cocycles) are exactly compactly supported locally constant functions (Cech degree zero). Compact support means vanishing off some compact set. The reverse direction uses connectedness of the unit interval. No higher degrees or claims about the topology of a particular stable set.
-/

namespace OMA.S_mo_394473

theorem main :
    ∀ (X A : Type) [TopologicalSpace X] [Zero A],
      (∀ x : X, IsOpen {y | Joined x y}) → ∀ f : X → A,
      ((∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f x = 0) ∧
        ∀ x y, Joined x y → f x = f y) ↔
      ((∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, f x = 0) ∧ IsLocallyConstant f) := by
  sorry

end OMA.S_mo_394473
