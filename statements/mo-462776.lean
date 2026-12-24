import Mathlib

/-!
Source: https://mathoverflow.net/questions/462776
Credit: @Kay0k1

Conditional parameter-space criterion for either equivalence relation: countably many compact witness spaces mapping continuously to a Hausdorff base give a countable union of closed loci. This is topological, not Zariski closedness or construction of Chow witnesses.
-/

namespace OMA.S_mo_462776

theorem main :
  ∀ (B : Type) [TopologicalSpace B] [T2Space B] (W : ℕ → Type)
    [∀ n, TopologicalSpace (W n)] [∀ n, CompactSpace (W n)]
    (f : ∀ n, W n → B), (∀ n, Continuous (f n)) →
    ∃ C : ℕ → Set B, (∀ n, IsClosed (C n)) ∧
      {b | ∃ n, ∃ w : W n, f n w = b} = ⋃ n, C n := by
  sorry

end OMA.S_mo_462776
