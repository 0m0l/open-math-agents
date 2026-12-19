import Mathlib

/-!
# Covering of the torus with simply connected open sets

Source: https://mathoverflow.net/questions/110122 (asked 19 October 2012).
Credit: @Toniii5422

The question, quoted: "Prove that it is impossible to cover the `n`-dimensional torus with `n`
simply-connected open sets. However, show one can do it with `n+1`."

The source asks for a proof of this claim (the comments there point to the cup product on the
cohomology of the torus and to the Lusternik-Schnirelmann category), so `main` states the claim
itself, both halves, for every `n ≥ 1`.

How the notions are read:
* The `n`-dimensional torus is Mathlib's `UnitAddTorus (Fin n)`, the product of `n` copies of the
  circle `UnitAddCircle = ℝ ⧸ ℤ`, with the product topology.
* A simply-connected open set is an open subset `U` whose subspace is a `SimplyConnectedSpace`:
  nonempty, path-connected, and with trivial fundamental group. This is the usual meaning of the
  word.
* Covering with `n` sets means a family `U : Fin n → Set _` whose union is the whole torus.
  Repetitions are allowed, so the first half also excludes covers by fewer than `n` sets, as the
  word impossible in the source requires.
* The torus is `n`-dimensional, so `n ≥ 1`. (For `n = 0` the torus is a point and both halves
  hold as well.)
-/

namespace OMA.S_mo_110122

/-- `U` covers `X` by simply connected open sets: every `U i` is open, every `U i` is simply
connected as a subspace, and the sets `U i` together cover `X`. -/
def IsSimplyConnectedOpenCover {X ι : Type*} [TopologicalSpace X] (U : ι → Set X) : Prop :=
  (∀ i, IsOpen (U i) ∧ SimplyConnectedSpace (U i)) ∧ ⋃ i, U i = Set.univ

/-- The `n`-dimensional torus cannot be covered by `n` simply connected open sets, but it can be
covered by `n + 1` of them. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    (¬ ∃ U : Fin n → Set (UnitAddTorus (Fin n)), IsSimplyConnectedOpenCover U) ∧
      ∃ U : Fin (n + 1) → Set (UnitAddTorus (Fin n)), IsSimplyConnectedOpenCover U := by
  sorry

end OMA.S_mo_110122
