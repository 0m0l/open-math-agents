import OMAReductions.R_mo_511383_R1

namespace OMA.R_mo_511383_R1_H2_R1

open OMA.S_mo_511383 (IsLeftIntegral IsLeftCoideal)

/-- Commutative Hopf algebras without a finite group-algebra model. -/
def H1 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H],
    (∀ a b : H, a * b = b * a) →
    (¬ ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (H ≃ₐc[ℂ] MonoidAlgebra ℂ G)) →
    ∀ (φ : Module.Dual ℂ H), φ ≠ 0 → IsLeftIntegral φ →
      ∀ L K : Subalgebra ℂ H, IsLeftCoideal L → IsLeftCoideal K →
        ∀ x ∈ L.toSubmodule ⊔ K.toSubmodule,
          (∀ y ∈ L.toSubmodule ⊔ K.toSubmodule, φ (x * y) = 0) → x = 0

/-- Noncommutative Hopf algebras without a finite group-algebra model. -/
def H2 : Prop :=
  ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H],
    (¬ ∀ a b : H, a * b = b * a) →
    (¬ ∃ (G : Type) (_ : Group G) (_ : Finite G),
      Nonempty (H ≃ₐc[ℂ] MonoidAlgebra ℂ G)) →
    ∀ (φ : Module.Dual ℂ H), φ ≠ 0 → IsLeftIntegral φ →
      ∀ L K : Subalgebra ℂ H, IsLeftCoideal L → IsLeftCoideal K →
        ∀ x ∈ L.toSubmodule ⊔ K.toSubmodule,
          (∀ y ∈ L.toSubmodule ⊔ K.toSubmodule, φ (x * y) = 0) → x = 0

theorem main : H1 → H2 → OMA.R_mo_511383_R1.H2 := by
  intro h1 h2 H _ _ _ _ hnot φ hφ hI L K hL hK x hx hz
  by_cases hcomm : ∀ a b : H, a * b = b * a
  · exact h1 H hcomm hnot φ hφ hI L K hL hK x hx hz
  · exact h2 H hcomm hnot φ hφ hI L K hL hK x hx hz

end OMA.R_mo_511383_R1_H2_R1
