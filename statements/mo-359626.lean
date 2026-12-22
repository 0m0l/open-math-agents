import Mathlib

/-!
# The Drinfeld center of an abelian rigid monoidal category

MathOverflow asks whether the Drinfeld–Majid center of an abelian rigid
monoidal category is abelian, in particular whether its monomorphisms are
kernels. https://mathoverflow.net/questions/359626

The answer is yes. The posted answer by AMaths gives the proof by transporting
half-braidings across limits and colimits. https://mathoverflow.net/a/359979

Mathlib's `Center C` is the Drinfeld–Majid center, with half-braidings and
the morphisms that commute with them. The conclusion expresses existence
of an abelian structure on its category. Mathlib has no preadditive
instance for the center, so the structure supplied here includes
preadditivity. Rigidity gives both adjoints to tensoring on either side,
which in particular makes tensoring additive.
-/

namespace OMA.S_mo_359626

open CategoryTheory

universe v u

theorem main : ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [RigidCategory C] [Abelian C], Nonempty (Abelian (Center C)) := by
  sorry

end OMA.S_mo_359626
