import Mathlib

/-!
# Nontrivial ZMod 12 3-cocycle on symmetric groups S_n (n >= 4)

For every n >= 4, there exists a ZMod 12-valued 3-cocycle c on the symmetric group S_n
whose cohomology class has order 12, i.e. for every nonzero alpha in ZMod 12,
alpha * c is not a 3-coboundary.

Source: https://mathoverflow.net/questions/314626
-/

namespace OMA.S_mo_314626

/-- The 3-cocycle condition for a map c : G -> G -> G -> ZMod 12. -/
def IsThreeCocycle {G : Type*} [Mul G] (c : G → G → G → ZMod 12) : Prop :=
  ∀ g g' g'' g''' : G,
    c g' g'' g''' - c (g * g') g'' g''' + c g (g' * g'') g''' -
      c g g' (g'' * g''') + c g g' g'' = 0

/-- The 3-coboundary condition for a map c : G -> G -> G -> ZMod 12. -/
def IsThreeCoboundary {G : Type*} [Mul G] (c : G → G → G → ZMod 12) : Prop :=
  ∃ f : G → G → ZMod 12, ∀ g g' g'' : G,
    c g g' g'' = f g' g'' - f (g * g') g'' + f g (g' * g'') - f g g'

theorem main : ∀ n : ℕ, 4 ≤ n →
    ∃ c : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ZMod 12,
      IsThreeCocycle c ∧
      ∀ α : ZMod 12, α ≠ 0 → ¬ IsThreeCoboundary (fun g g' g'' => α * c g g' g'') := by
  sorry

end OMA.S_mo_314626

