import Mathlib

/-!
# Reduced fibres over closed points: the criterion is etaleness
Source: https://mathoverflow.net/questions/57390
The asker wants a criterion on a flat finite morphism of finite type algebras over a perfect
field `k`, `A -> B`, ensuring that `B / m B` is reduced for every maximal ideal `m` of `A`.
Claim: over a perfect field, for `A -> B` flat and finite (both finite type `k`-algebras), all
fibres over closed points are reduced if and only if `B` is etale over `A`.
-/

namespace OMA.S_mo_57390

theorem main : ∀ (k A B : Type) [Field k] [PerfectField k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    [Algebra A B] [IsScalarTower k A B] [Module.Finite A B] [Module.Flat A B],
    (∀ m : Ideal A, m.IsMaximal → IsReduced (B ⧸ m.map (algebraMap A B))) ↔
      Algebra.Etale A B := by
  sorry

end OMA.S_mo_57390
