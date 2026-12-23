import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# General Algorithm to Find a Primitive Element from Intermediate Fields

Source: https://math.stackexchange.com/questions/391917/is-there-a-general-algorithm-to-find-a-primitive-element-of-a-given-finite-exten

The question asks whether there is a general algorithm to find a primitive element
of a finite field extension `F / k` when its finitely many intermediate fields are
given (and specifically asks about linear combinations as in `ℚ(√2, √3)/ℚ`, the
finite separable case, and extensions of `ℚ`).

The answer is YES in full generality, without even assuming separability:
1. For any field extension `F / k` with finite set `S` of proper intermediate fields,
   any finite generating tuple `g : Fin (r + 1) → F` of `F / k`, and any finite search
   set `C : Finset k` with `S.card < C.card` (for example `C = {0, 1, ..., S.card}`
   whenever `CharZero k`, in particular for extensions of `ℚ`), iterating a bounded
   linear-combination search over `C` finds coefficients `c : Fin (r + 1) → k` with
   `c 0 = 1` and `c i ∈ C` (for `i ≠ 0`) such that `∑ i, algebraMap k F (c i) * g i`
   is a primitive element of `F / k`.
2. In the remaining case where `k` is finite and `F / k` is finite-dimensional, `F`
   itself is finite and exhaustive search over `F` finds a primitive element `α`
   avoiding every proper intermediate field in `S`.
-/

namespace OMA.S_mse_391917

/-- Algorithmic primitive element theorem (MSE 391917): given the finite set `S` of all
proper intermediate fields of `F / k`, either (1) any search set `C ⊆ k` of size greater
than `S.card` yields a primitive linear combination `g 0 + ∑_{i > 0} c i * g i` with
`c i ∈ C`, or (2) when `k` is finite and `F / k` is finite-dimensional, `F` is finite and
contains a primitive element avoiding every proper intermediate field in `S`. -/
theorem main :
    ∀ (k F : Type*) [Field k] [Field F] [Algebra k F]
      (S : Finset (IntermediateField k F)),
      (∀ M : IntermediateField k F, M ∈ S ↔ M ≠ ⊤) →
      (∀ (C : Finset k), S.card < C.card →
        ∀ (r : ℕ) (g : Fin (r + 1) → F),
          IntermediateField.adjoin k (Set.range g) = ⊤ →
          ∃ c : Fin (r + 1) → k,
            c 0 = 1 ∧ (∀ i : Fin (r + 1), i ≠ 0 → c i ∈ C) ∧
            IntermediateField.adjoin k
              {∑ i : Fin (r + 1), algebraMap k F (c i) * g i} = ⊤) ∧
      (Finite k → Module.Finite k F →
        Finite F ∧
        ∃ α : F, (∀ M ∈ S, α ∉ M) ∧ IntermediateField.adjoin k {α} = ⊤) := by
  sorry

end OMA.S_mse_391917
