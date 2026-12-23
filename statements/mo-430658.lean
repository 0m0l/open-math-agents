import Mathlib

/-!
# Is there a condensation of a closed subset of $\kappa^\omega$ onto $\kappa^\omega\setminus A$ …?

Source: https://mathoverflow.net/questions/430658 (Alexander Osipov, CC BY-SA 4.0).
Credit: @jeremyfo

The source: "Let `ℵ₁ ≤ κ < 𝔠` and `A ⊂ κ^ω` such that `|A| ≤ κ`. Is there a condensation (i.e. a
bijective continuous mapping) of a closed subset of `κ^ω` onto `κ^ω ∖ A`?"

`main` states the positive answer: for every cardinal `κ` with `ℵ₁ ≤ κ < 𝔠` and every subset
`A` of `κ^ω` of cardinality at most `κ`, some closed subset of `κ^ω` admits a continuous
bijection onto `κ^ω ∖ A`.

Reading choices, where the source leaves something implicit:
* `κ^ω` is the countable power of the discrete space of cardinality `κ`, with the product
  topology. The discrete space is a type `K` with the discrete topology and `ℵ₁ ≤ #K < 𝔠`; a
  type in the lowest universe suffices because `#K < 𝔠`.
* The closed subset and `κ^ω ∖ A` carry the subspace topologies.

Status (not part of the statement): no answer was posted.

Not stated here: the second question of the source (the same for `B ∖ A`, where `B ⊇ A` is a
closed subset of `κ^ω` of weight `κ`), which the source says is equivalent to the first, and
the variant asking only for a continuous surjection.
-/

namespace OMA.S_mo_430658

open Cardinal

theorem main :
    ∀ (K : Type) [TopologicalSpace K] [DiscreteTopology K], ℵ₁ ≤ #K → #K < 𝔠 →
      ∀ A : Set (ℕ → K), #A ≤ #K →
        ∃ (F : Set (ℕ → K)) (f : F → (Aᶜ : Set (ℕ → K))),
          IsClosed F ∧ Continuous f ∧ Function.Bijective f := by
  sorry

end OMA.S_mo_430658
