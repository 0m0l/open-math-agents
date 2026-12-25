import Mathlib

/-!
Source: https://mathoverflow.net/questions/120951
Credit: @Kay0k1

Degree-zero normalization model of a split nodal curve: ordinary sections are branch functions matching across each node; intersection sections are unrestricted. Comparison is onto exactly when every node is a self-loop. The geometric descriptions of sections are inputs.
-/

namespace OMA.S_mo_120951

theorem main :
  ∀ (B N : Type) (l r : N → B) (K : Type) [Field K],
    Function.Surjective (fun f : {g : B → K // ∀ n, g (l n) = g (r n)} => f.val) ↔
      ∀ n, l n = r n := by
  sorry

end OMA.S_mo_120951
