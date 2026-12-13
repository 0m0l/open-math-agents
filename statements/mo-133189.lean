import Mathlib
/-! # When relative Lie algebra cohomology of a parabolic subalgebra is trivial?
https://mathoverflow.net/questions/133189

Additional examples via the positive-degree BGG formulation: symmetric rank two
with Cartan off-diagonal entries -m, m ≥ 3, retaining the first vertex.
Coordinates are evaluations on the two simple coroots. Minimal right coset
representatives for the first simple reflection are the identity and the
alternating words ending in the second reflection (infinite dihedral group).
-/
namespace OMA.S_mo_133189

def refl (m : ℤ) (first : Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  if first then (-p.1, p.2 + m*p.1) else (p.1 + m*p.2, -p.2)

def act (m : ℤ) (w : List Bool) (p : ℤ × ℤ) : ℤ × ℤ :=
  w.foldr (refl m) p

theorem main : ∀ (m : ℤ), 3 ≤ m → ∀ w : List Bool,
    w.IsChain (· ≠ ·) → w.getLast? = some false →
    (act m w (1,1)).1 - 1 ≠ 0 := by sorry
end OMA.S_mo_133189
