import Mathlib

/-!
Source: https://mathoverflow.net/questions/429637
Credit: @Kay0k1

Mod-two bar model only: the cyclic carry cocycle squares to a cochain pairing to one on the explicit degree-four bar cycle sum [1|i|1|j]. Every coboundary pairs to zero by cyclic reindexing. No manifold realization.
-/

namespace OMA.S_mo_429637

theorem main :
  let b : ZMod 4 → ZMod 4 → ZMod 2 := fun x y => if x.val + y.val ≥ 4 then 1 else 0
  (∀ x y z, b y z + b x (y + z) = b (x + y) z + b x y) ∧
  (∑ i : ZMod 4, ∑ j : ZMod 4, b 1 i * b 1 j) = 1 ∧
  ∀ g : ZMod 4 → ZMod 4 → ZMod 4 → ZMod 2,
    (∑ i : ZMod 4, ∑ j : ZMod 4, (g i 1 j + g (1+i) 1 j + g 1 (i+1) j +
      g 1 i (1+j) + g 1 i 1)) = 0 := by
  sorry

end OMA.S_mo_429637
