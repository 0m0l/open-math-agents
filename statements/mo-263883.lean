import Mathlib

/-!
# MacLane's universality theorem for Hahn series fields

Source: https://mathoverflow.net/q/263883 (Theorem 3 of MacLane 1939, quoted in the question body).

Let `Γ` be a nontrivial divisible linearly ordered abelian group (so there exists a nonzero element
in `Γ`, and for every nonzero `n : ℤ` and `α : Γ` there exists `γ : Γ` with `n • γ = α`), and let
`K` be an algebraically closed field. We state that the Hahn series field `HahnSeries Γ K` is:
1. algebraically closed (`IsAlgClosed (HahnSeries Γ K)`), and
2. universal among fields of the same characteristic and cardinality: every field `F'` with
   `ringChar F' = ringChar K` and `Cardinal.mk F' = Cardinal.mk (HahnSeries Γ K)` admits a ring
   homomorphism (hence a field embedding) `F' →+* HahnSeries Γ K`.

We use Mathlib's `HahnSeries Γ K` for `K{t^Γ}` (whose field instance is supplied by
`HahnSeries.instField`), `IsAlgClosed`, `ringChar`, and `Cardinal.mk`. We do not formalize the
open `𝔽₁` / characteristic-one analogue asked about in the question body.

Credit: @yhay81
-/

namespace OMA.S_mo_263883

universe u

theorem main : ∀ {K : Type u} [Field K] [IsAlgClosed K] {Γ : Type u} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Nontrivial Γ], (∀ (n : ℤ) (α : Γ), n ≠ 0 → ∃ γ : Γ, n • γ = α) → IsAlgClosed (HahnSeries Γ K) ∧ (∀ (F' : Type u) [Field F'], ringChar F' = ringChar K → Cardinal.mk F' = Cardinal.mk (HahnSeries Γ K) → Nonempty (F' →+* HahnSeries Γ K)) := by sorry

end OMA.S_mo_263883
