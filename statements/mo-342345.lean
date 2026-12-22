import Mathlib

/-!
# Prescribing the cyclic edge intersection in a tree right-angled Artin group

Source: https://mathoverflow.net/questions/342345/finite-index-subgroup-of-hnn-extension

The original last paragraph requests a finite-index subgroup of M that
contains the prescribed power s₁^m and excludes s₁. We determine the entire
intersection with the cyclic edge subgroup and get a normal subgroup of M.
Use the preceding assumption that s₁ is conjugate to a positive power of
the vertex generator c giving the cyclic edge group.

The formula holds for every subgroup M of the tree right-angled Artin
group containing s₁, including the finite-index HNN subgroup of the post.
The constructed subgroup is the kernel on M of the c-coordinate
homomorphism modulo n*m. Hence no separate choice of a finite-index
subgroup in the vertex group A is required. The Hamilton citation in the
comments gives separation, while the construction here is explicit and
specifies the intersection exactly.
-/

namespace OMA.S_mo_342345

def commutators {V : Type} (L : SimpleGraph V) : Set (FreeGroup V) :=
  {r | ∃ v w, L.Adj v w ∧ r =
    FreeGroup.of v * FreeGroup.of w * (FreeGroup.of v)⁻¹ * (FreeGroup.of w)⁻¹}

abbrev GraphGroup {V : Type} (L : SimpleGraph V) := PresentedGroup (commutators L)

abbrev vertex {V : Type} (L : SimpleGraph V) (v : V) : GraphGroup L :=
  PresentedGroup.of v

theorem main : ∀ {V : Type} (L : SimpleGraph V) (c : V) (n m : ℕ),
    0 < n → 1 < m → ∀ (g : GraphGroup L) (M : Subgroup (GraphGroup L)) (s : M),
    (s : GraphGroup L) = g * vertex L c ^ n * g⁻¹ →
    ∃ N : Subgroup M, N.FiniteIndex ∧ N.Normal ∧
      ∀ j : ℤ, s ^ j ∈ N ↔ (m : ℤ) ∣ j := by
  sorry

end OMA.S_mo_342345
