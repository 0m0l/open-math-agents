import Mathlib

/-!
# Computation of Ext(Z^N,Z)

Source: https://mathoverflow.net/questions/130836
Credit: @bufoproover

What is `Ext¹_ℤ(ℤ^ℕ, ℤ)`, where `ℤ^ℕ` stands for the infinite product
`∏ n ∈ ℕ, ℤ`?

The product is the group of all integer sequences indexed by `0, 1, 2, …`,
with pointwise addition. Ext is taken in degree one in the category of
abelian groups. The computation is up to additive isomorphism: the group
is the direct sum of `2^(2^ℵ₀)` copies of `ℚ` and `2^(2^ℵ₀)` copies of `ℚ/ℤ`.
Each family is indexed by `Set (Set ℕ)` and has finite support. The two
direct sums are combined by a binary product, and `AddCircle (1 : ℚ)`
is the additive quotient of `ℚ` by the subgroup of integer multiples of `1`.
-/

namespace OMA.S_mo_130836

open CategoryTheory

theorem main :
    letI := HasExt.standard AddCommGrpCat.{0}
    Nonempty
      (Abelian.Ext (AddCommGrpCat.of (ℕ → ℤ)) (AddCommGrpCat.of ℤ) 1 ≃+
        (DirectSum (Set (Set ℕ)) (fun _ => ℚ) ×
          DirectSum (Set (Set ℕ)) (fun _ => AddCircle (1 : ℚ)))) := by
  sorry

end OMA.S_mo_130836
