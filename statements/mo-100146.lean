import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.OrderOfElement

/-!
# When is `g ⊗ g = 0` in `G ⊗_ℤ G`?

Source: https://mathoverflow.net/questions/100146, comments under the question (the question
has no answer). Asking when the cohomology cross product square `x × x` is nonzero, a
commenter reduces the question, via the Künneth theorem, to: for an element `g` of an abelian
group `G`, when is `g ⊗ g = 0` in `G ⊗_ℤ G`? The comment says this cannot happen when `G` is
torsion-free, asks whether it is enough that `g` generates an infinite cyclic subgroup, and
notes that it does happen for `g = 2` in `ℤ/4`.
Credit: @yhay81

Conventions. Abelian groups are `AddCommGroup`s, viewed as `ℤ`-modules; `⊗` is `⊗[ℤ]`.
"`g` generates an infinite cyclic subgroup" is `addOrderOf g = 0`.

Stated here: (i) if `g` has infinite order then `g ⊗ g ≠ 0` (answering the comment's question
affirmatively; it covers nonzero `g` in a torsion-free group); (ii) `2 ⊗ 2 = 0` in
`ℤ/4 ⊗_ℤ ℤ/4`.

Not stated: the Künneth reduction and the topological question about cross products.
-/

namespace OMA.S_mo_100146

open TensorProduct

/-- `g ⊗ g ≠ 0` for `g` of infinite order, while `2 ⊗ 2 = 0` in `ℤ/4 ⊗ ℤ/4`. -/
theorem main :
    (∀ (G : Type) [AddCommGroup G] (g : G), addOrderOf g = 0 → g ⊗ₜ[ℤ] g ≠ 0) ∧
    (2 : ZMod 4) ⊗ₜ[ℤ] (2 : ZMod 4) = 0 := by
  sorry

end OMA.S_mo_100146
