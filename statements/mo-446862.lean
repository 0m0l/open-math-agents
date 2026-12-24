import Mathlib

/-!
# Morita-invertible algebras, Brauer group, and non-triviality over `ℝ`

Source: https://mathoverflow.net/q/446862 (comment [0] on the question, third comment
in chronological order: the decategorified statement for algebras over a field `K`).

The question asks about fusion 2-categories, 4d TQFT state-sums, and invariants of
Morita equivalence classes beyond the Drinfeld center. The third comment remarks on
the decategorified case of algebras over an arbitrary field `K`:
1. Morita-invertible `K`-algebras are central simple `K`-algebras. Here, for any
   nontrivial finite-dimensional `K`-algebra `A`, `A ⊗[K] Aᵐᵒᵖ` is Morita equivalent
   to `K` if and only if `A` is central and simple over `K`.
2. Brauer equivalence implies Morita equivalence, and the Brauer equivalence classes
   `BrauerGroup.{u, u} K` admit a `CommGroup` structure whose multiplication is induced
   by tensor product over `K`, identity by `K`, and inverse by the opposite algebra
   `Aᵐᵒᵖ`.
3. Over `K = ℝ`, the Brauer group is nontrivial and the center does not determine the
   Morita equivalence class: `ℝ` and the real quaternion algebra `ℍ[ℝ]` are both
   finite-dimensional central simple (and Azumaya) `ℝ`-algebras with trivial centers
   (`Subalgebra.center ℝ _ = ⊥`), yet they are neither Brauer equivalent nor Morita
   equivalent.

Not stated: the fusion 1- and 2-category, 3d/4d TQFT, Drinfeld center, and Witt group
assertions in the question body and first two comments, and the general converse that
Morita equivalence implies Brauer equivalence for central simple algebras (though the
concrete separation between `ℝ` and `ℍ[ℝ]` is stated for both).

Conventions: `CSA.{u, u} K`, `IsBrauerEquivalent`, `BrauerGroup.{u, u} K`,
`Brauer.CSA_Setoid`, `Algebra.IsCentral`, `IsSimpleRing`, `IsMoritaEquivalent`,
`IsAzumaya`, and `Quaternion ℝ` (`ℍ[ℝ]`) are Mathlib's definitions.

Credit: @yhay81
-/

namespace OMA.S_mo_446862

open scoped TensorProduct Quaternion

universe u

theorem main :
    (∀ (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A]
        [Nontrivial A],
        IsMoritaEquivalent K (A ⊗[K] Aᵐᵒᵖ) K ↔ Algebra.IsCentral K A ∧ IsSimpleRing A) ∧
    (∀ (K : Type u) [Field K] (A B : CSA.{u, u} K),
        IsBrauerEquivalent A B → IsMoritaEquivalent K A B) ∧
    (∀ (K : Type u) [Field K],
        ∃ (mul : CSA.{u, u} K → CSA.{u, u} K → CSA.{u, u} K)
          (one : CSA.{u, u} K)
          (inv : CSA.{u, u} K → CSA.{u, u} K)
          (g : CommGroup (BrauerGroup.{u, u} K)),
          (∀ A B : CSA.{u, u} K, Nonempty ((mul A B) ≃ₐ[K] (A ⊗[K] B))) ∧
          Nonempty (one ≃ₐ[K] K) ∧
          (∀ A : CSA.{u, u} K, Nonempty ((inv A) ≃ₐ[K] Aᵐᵒᵖ)) ∧
          (∀ A B : CSA.{u, u} K,
            g.mul (Quotient.mk (Brauer.CSA_Setoid K) A)
              (Quotient.mk (Brauer.CSA_Setoid K) B) =
              Quotient.mk (Brauer.CSA_Setoid K) (mul A B)) ∧
          g.one = Quotient.mk (Brauer.CSA_Setoid K) one ∧
          (∀ A : CSA.{u, u} K,
            g.inv (Quotient.mk (Brauer.CSA_Setoid K) A) =
              Quotient.mk (Brauer.CSA_Setoid K) (inv A))) ∧
    (∃ (rCSA hCSA : CSA.{0, 0} ℝ),
        Nonempty (rCSA ≃ₐ[ℝ] ℝ) ∧
        Nonempty (hCSA ≃ₐ[ℝ] ℍ[ℝ]) ∧
        IsAzumaya ℝ ℝ ∧
        IsAzumaya ℝ ℍ[ℝ] ∧
        Subalgebra.center ℝ ℝ = ⊥ ∧
        Subalgebra.center ℝ ℍ[ℝ] = ⊥ ∧
        (Quotient.mk (Brauer.CSA_Setoid ℝ) rCSA : BrauerGroup.{0, 0} ℝ) ≠
          Quotient.mk (Brauer.CSA_Setoid ℝ) hCSA ∧
        ¬ IsMoritaEquivalent ℝ ℝ ℍ[ℝ]) := by
  sorry

end OMA.S_mo_446862
