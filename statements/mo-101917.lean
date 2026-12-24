import Mathlib

/-!
Source: https://mathoverflow.net/questions/101917
Credit: @Kay0k1

Periodic dynamics on any space: every finite observation has at most k^p distinct orbit names of any length for period p and alphabet size k. This uniform complexity bound is the zero entropy mechanism; no general smooth Ruelle theorem.
-/

namespace OMA.S_mo_101917

theorem main :
  ∀ (X : Type) (f : X → X) (p k : ℕ), ∀ hp : 0 < p, f^[p] = id →
    ∀ (obs : X → Fin k) (N : ℕ),
    Set.range (fun x : X => fun i : Fin N => obs (f^[i.val] x)) ⊆
      Set.range (fun w : Fin p → Fin k => fun i : Fin N => w ⟨i.val % p, Nat.mod_lt _ hp⟩) ∧
    (Set.range (fun x : X => fun i : Fin N => obs (f^[i.val] x))).ncard ≤ k^p := by
  sorry

end OMA.S_mo_101917
