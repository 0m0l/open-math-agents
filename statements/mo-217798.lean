import Mathlib

/-!
# Relation between complex Clifford algebras and Azumaya algebras

Source: https://mathoverflow.net/questions/217798

Over `ℂ`, let `Q : QuadraticForm ℂ V` be a quadratic form on an `n`-dimensional
complex vector space `V` (`n = Module.finrank ℂ V`). We completely classify when
the classical Clifford algebra `CliffordAlgebra Q` and its even subalgebra
`CliffordAlgebra.even Q` are Azumaya algebras over `ℂ` (and over their center):

1. If `Q` is nondegenerate (`(QuadraticMap.associated Q).SeparatingLeft`):
   - When `Even n`, `CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ`,
     so `IsAzumaya ℂ (CliffordAlgebra Q)` holds, and `CliffordAlgebra.even Q` is Azumaya
     over `ℂ` iff `n = 0` (for `n = 2m ≥ 2`, `CliffordAlgebra.even Q ≃ₐ[ℂ] M_{2^{m-1}}(ℂ) × M_{2^{m-1}}(ℂ)`).
   - When `Odd n` (in particular for `n = 3`),
     `CliffordAlgebra Q ≃ₐ[ℂ] Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ × Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ`,
     so `CliffordAlgebra Q` is NOT Azumaya over `ℂ` (its center is `ℂ × ℂ`),
     whereas `CliffordAlgebra Q` IS Azumaya over its center `Subalgebra.center ℂ (CliffordAlgebra Q)`,
     and its even subalgebra `CliffordAlgebra.even Q ≃ₐ[ℂ] Matrix (Fin (2 ^ (n / 2))) (Fin (2 ^ (n / 2))) ℂ`
     IS Azumaya over `ℂ`.
2. In full generality (for every finite-dimensional quadratic form `Q` over `ℂ`):
   `IsAzumaya ℂ (CliffordAlgebra Q) ↔ (QuadraticMap.associated Q).SeparatingLeft ∧ Even (Module.finrank ℂ V)`,
   and when `Q` is nondegenerate, `IsAzumaya (Subalgebra.center ℂ (CliffordAlgebra Q)) (CliffordAlgebra Q)`
   holds for every dimension `n`, while `IsAzumaya ℂ (CliffordAlgebra.even Q) ↔ Module.finrank ℂ V = 0 ∨ Odd (Module.finrank ℂ V)`.
-/

namespace OMA.S_mo_217798

universe u

theorem main :
    (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (Q : QuadraticForm ℂ V),
      (IsAzumaya ℂ (CliffordAlgebra Q) ↔
        (QuadraticMap.associated Q).SeparatingLeft ∧ Even (Module.finrank ℂ V)) ∧
      ((QuadraticMap.associated Q).SeparatingLeft →
        IsAzumaya (Subring.center (CliffordAlgebra Q)) (CliffordAlgebra Q) ∧
        (IsAzumaya ℂ (CliffordAlgebra.even Q) ↔
          Module.finrank ℂ V = 0 ∨ Odd (Module.finrank ℂ V)) ∧
        (Even (Module.finrank ℂ V) →
          Nonempty (CliffordAlgebra Q ≃ₐ[ℂ]
            Matrix (Fin (2 ^ (Module.finrank ℂ V / 2)))
              (Fin (2 ^ (Module.finrank ℂ V / 2))) ℂ) ∧
          (2 ≤ Module.finrank ℂ V →
            Nonempty (CliffordAlgebra.even Q ≃ₐ[ℂ]
              Matrix (Fin (2 ^ (Module.finrank ℂ V / 2 - 1)))
                (Fin (2 ^ (Module.finrank ℂ V / 2 - 1))) ℂ ×
              Matrix (Fin (2 ^ (Module.finrank ℂ V / 2 - 1)))
                (Fin (2 ^ (Module.finrank ℂ V / 2 - 1))) ℂ))) ∧
        (Odd (Module.finrank ℂ V) →
          Nonempty (CliffordAlgebra Q ≃ₐ[ℂ]
            Matrix (Fin (2 ^ (Module.finrank ℂ V / 2)))
              (Fin (2 ^ (Module.finrank ℂ V / 2))) ℂ ×
            Matrix (Fin (2 ^ (Module.finrank ℂ V / 2)))
              (Fin (2 ^ (Module.finrank ℂ V / 2))) ℂ) ∧
          Nonempty (Subalgebra.center ℂ (CliffordAlgebra Q) ≃ₐ[ℂ] ℂ × ℂ) ∧
          Nonempty (CliffordAlgebra.even Q ≃ₐ[ℂ]
            Matrix (Fin (2 ^ (Module.finrank ℂ V / 2)))
              (Fin (2 ^ (Module.finrank ℂ V / 2))) ℂ)))) := by
  sorry

end OMA.S_mo_217798
