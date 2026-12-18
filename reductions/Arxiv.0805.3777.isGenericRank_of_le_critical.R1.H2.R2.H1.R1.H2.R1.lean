import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1
import Mathlib

/-!
Separate the 7×m×m square family from the remaining unbounded
critical-format square family. Neither child is asserted as proved.
The parent is the already published finite 7×8 split, hence the
reduction preserves its excluded (7,8) restriction literally.
-/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1

/-- Entire seven-slice square family, to be discharged from finite
base and border certificates plus the existing tensor growth theorem. -/
def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m →
    let r := 7*m*m ⌈/⌉ (7+m+m-2)
    let D := 2*(7*m*m)+1
    ∃ x : Fin r → Fin 7 → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin 7 → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin 7 → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

/-- All admissible square formats with first coordinate different from seven. -/
def H2 : Prop :=
  ∀ a m : ℕ, 3 ≤ a → a ≤ m → m < (a-1)*(m-1) →
    (∀ p : ℕ, (a,m,m) ≠ (3,2*p+1,2*p+1)) →
    a ≠ 5 → a ≠ 6 → a ≠ 7 →
    let r := a*m*m ⌈/⌉ (a+m+m-2)
    let D := 2*(a*m*m)+1
    ∃ x : Fin r → Fin a → Fin D,
    ∃ y : Fin r → Fin m → Fin D,
    ∃ z : Fin r → Fin m → Fin D,
      ∀ T : Fin a → Fin m → Fin m → ℂ,
        ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ,
        ∃ w : Fin r → Fin m → ℂ,
          ∀ i j k,
            T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
              ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

theorem main : H1 → H2 →
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1.H2 := by
  intro h7 hrest a m ha ham hc hexc h5 h6 h78
  by_cases h : a = 7
  · subst a
    exact h7 m (by omega)
  · exact hrest a m ha ham hc hexc h5 h6 h

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H1_R1_H2_R1
