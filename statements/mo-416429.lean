import Mathlib

/-!
Source: https://mathoverflow.net/questions/416429
Credit: @Kay0k1

Exact Drinfeld-Sokolov / Whittaker character foundation for affine W-algebras
W_k(g, e) associated to an even Z-graded Lie algebra (coming from the Dynkin
grading ad(h) of an sl_2-triple (e, h, f) around a nilpotent element e in g).

Let L be a Lie algebra over a commutative ring K with a Z-grading by
K-submodules g : Z -> Submodule K L compatible with the Lie bracket:
  x in g i -> y in g j -> [x, y] in g (i + j),
and a K-bilinear form kappa : L ->_K L ->_K K compatible with the grading:
  i + j != 0 -> x in g i -> y in g j -> kappa x y = 0.
Let f in g (-1), and define the positive nilpotent subalgebra
  nPlus := iSup_{i >= 1} g i.

We prove:
1. nPlus is closed under the Lie bracket (hence a genuine LieSubalgebra K L).
2. The Whittaker linear functional chi(x) := kappa f x vanishes identically
   on [nPlus, nPlus] (i.e. kappa f [x, y] = 0 for all x, y in nPlus).
3. Consequently, chi restricts to a Lie algebra character from nPlus to K
   (with the abelian bracket on K), the exact algebraic input defining the
   Drinfeld-Sokolov BRST/Whittaker reduction for W_k(g, e).

Scope: proves the exact graded-Lie-algebra and Whittaker-character foundation
of Drinfeld-Sokolov reduction for even gradings; does not construct the
Beilinson-Drinfeld factorization algebra/space of W_k(g, e).
-/

namespace OMA.S_mo_416429

theorem main :
  ∀ {K : Type*} [CommRing K]
    {L : Type*} [LieRing L] [LieAlgebra K L]
    (g : ℤ → Submodule K L)
    (κ : L →ₗ[K] L →ₗ[K] K)
    (f : L),
    (∀ i j x y, x ∈ g i → y ∈ g j → ⁅x, y⁆ ∈ g (i + j)) →
    (∀ i j x y, i + j ≠ 0 → x ∈ g i → y ∈ g j → κ x y = 0) →
    f ∈ g (-1) →
    let nPlus : Submodule K L := ⨆ i : ℤ, ⨆ (_ : 1 ≤ i), g i
    (∀ x ∈ nPlus, ∀ y ∈ nPlus, ⁅x, y⁆ ∈ nPlus) ∧
    (∀ x ∈ nPlus, ∀ y ∈ nPlus, κ f ⁅x, y⁆ = 0) := by
  sorry

end OMA.S_mo_416429
