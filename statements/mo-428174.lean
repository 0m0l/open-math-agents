import Mathlib

/-!
# A ℤ-basis for a module presented by a pseudobasis over a number field

Source: https://mathoverflow.net/questions/428174

Credit: @pankajarm

Let `K` be a number field of degree `d` over `ℚ` with ring of integers `𝓞 K`, and let
`𝓜 = 𝔞₁ v₁ ⊕ ⋯ ⊕ 𝔞ₙ vₙ ⊆ Kᵐ` be given by a pseudobasis `(V, 𝔄)`: vectors `vᵢ ∈ Kᵐ` and
fractional ideals `𝔞ᵢ` of `𝓞 K`. The asker wants a ℤ-basis of `𝓜` and asks whether it is
given by the block matrix whose `i`-th column block is `vᵢ` multiplied by a ℤ-basis of `𝔞ᵢ`.

We answer yes: whenever `vᵢ` are `K`-linearly independent (so the sum is direct, as in the
question) and, for each `i`, the family `(β i j)_{j < d}` is a ℤ-basis of `𝔞ᵢ`, the `n·d`
vectors `β i j • vᵢ` are ℤ-linearly independent and their ℤ-span is exactly `𝓜`.

Reading choices.
* `Kᵐ` is `Fin m → K`; the module `𝓜` is the set of sums `∑ xᵢ • vᵢ` with `xᵢ ∈ 𝔞ᵢ`.
* A ℤ-basis of `𝔞ᵢ` is a ℤ-linearly independent family indexed by `Fin d`, where
  `d = [K : ℚ]`, whose ℤ-span (as a subset of `K`) is the underlying set of `𝔞ᵢ`.
* Fractional ideals are `FractionalIdeal (𝓞 K)⁰ K`.
-/

namespace OMA.S_mo_428174

open scoped NumberField

/-- The module `𝔞₁ v₁ + ⋯ + 𝔞ₙ vₙ ⊆ Kᵐ` attached to a pseudobasis `(v, 𝔞)`. -/
def pseudoSpan {K : Type} [Field K] [NumberField K] {m n : ℕ}
    (𝔞 : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (v : Fin n → Fin m → K) :
    Set (Fin m → K) :=
  {w | ∃ x : Fin n → K, (∀ i, x i ∈ 𝔞 i) ∧ ∑ i, x i • v i = w}

/-- `β` is a ℤ-basis of the fractional ideal `𝔞`. -/
def IsZBasisOf {K : Type} [Field K] [NumberField K] {d : ℕ}
    (β : Fin d → K) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) : Prop :=
  LinearIndependent ℤ β ∧
    ((Submodule.span ℤ (Set.range β) : Submodule ℤ K) : Set K) =
      ((𝔞 : Submodule (𝓞 K) K) : Set K)

/-- The candidate ℤ-generators `β i j • vᵢ` of `𝓜` (the columns of the block matrix). -/
def blockFamily {K : Type} [Field K] {m n d : ℕ}
    (β : Fin n → Fin d → K) (v : Fin n → Fin m → K) : Fin n × Fin d → Fin m → K :=
  fun ij => β ij.1 ij.2 • v ij.1

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (d m n : ℕ), Module.finrank ℚ K = d →
      ∀ (𝔞 : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (v : Fin n → Fin m → K)
        (β : Fin n → Fin d → K),
        LinearIndependent K v → (∀ i, IsZBasisOf (β i) (𝔞 i)) →
        LinearIndependent ℤ (blockFamily β v) ∧
          ((Submodule.span ℤ (Set.range (blockFamily β v)) : Submodule ℤ (Fin m → K)) :
            Set (Fin m → K)) = pseudoSpan 𝔞 v := by
  sorry

end OMA.S_mo_428174
